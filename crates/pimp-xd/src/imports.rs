//! Sandboxed `.xd` relative import resolver and recursive script loader.
//!
//! Enforces Blind's exact sandbox rules:
//! - relative paths only (no leading `/` or `\` or Windows drive prefixes),
//! - no `..` traversal components,
//! - no Windows reserved device names (`CON`, `PRN`, `AUX`, `NUL`, `COM1..9`, `LPT1..9`, etc.),
//! - canonical symlink resolution stays strictly within the importing file's directory,
//! - cycle detection and diamond-import deduplication.

use crate::ast::{Script, XdError};
use std::path::{Path, PathBuf};

#[cfg(not(target_arch = "wasm32"))]
use crate::ast::Stmt;
#[cfg(not(target_arch = "wasm32"))]
use crate::parser::parse_script;
#[cfg(not(target_arch = "wasm32"))]
use std::collections::HashSet;

fn is_windows_reserved(name: &str) -> bool {
    if name.is_empty() || name.ends_with('.') || name.ends_with(' ') {
        return true;
    }
    if name
        .chars()
        .any(|c| (c as u32) < 32 || matches!(c, '<' | '>' | ':' | '"' | '|' | '?' | '*'))
    {
        return true;
    }
    let stem = name
        .split('.')
        .next()
        .unwrap_or(name)
        .trim_end_matches(' ');
    let upper = stem.to_ascii_uppercase();
    if matches!(
        upper.as_str(),
        "CON" | "PRN" | "AUX" | "NUL" | "CONIN$" | "CONOUT$"
    ) {
        return true;
    }
    if let Some(rest) = upper
        .strip_prefix("COM")
        .or_else(|| upper.strip_prefix("LPT"))
    {
        let mut chars = rest.chars();
        if let (Some(ch), None) = (chars.next(), chars.next()) {
            return matches!(ch, '1'..='9' | '\u{00b9}' | '\u{00b2}' | '\u{00b3}');
        }
    }
    false
}

/// Pure, target-independent sandbox validation for an import relative path.
///
/// Returns normalized safe path components on success.
pub fn validate_import_rel_path(rel: &str, line: usize) -> Result<Vec<String>, XdError> {
    let normalized = rel.replace('\\', "/");
    if normalized.is_empty() {
        return Err(XdError::new(line, "import path cannot be empty"));
    }
    let bytes = normalized.as_bytes();
    let has_drive = bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':';
    if normalized.starts_with('/') || has_drive {
        return Err(XdError::new(
            line,
            "import paths must be relative to the importing file's directory",
        ));
    }
    if matches!(normalized.rsplit('/').next(), Some("" | ".")) {
        return Err(XdError::new(
            line,
            format!("invalid import file path \"{rel}\""),
        ));
    }
    let mut parts = Vec::new();
    for part in normalized.split('/') {
        if part.is_empty() || part == "." {
            continue;
        }
        if part == ".." {
            return Err(XdError::new(
                line,
                "import paths cannot contain '..'; use a file in this directory or a subdirectory",
            ));
        }
        if is_windows_reserved(part) {
            return Err(XdError::new(
                line,
                format!("invalid or reserved import path component \"{part}\""),
            ));
        }
        parts.push(part.to_string());
    }
    if parts.is_empty() {
        return Err(XdError::new(
            line,
            format!("invalid import file path \"{rel}\""),
        ));
    }
    Ok(parts)
}

/// Resolve a relative import path strictly within `base_dir` (checking canonical symlinks).
pub fn resolve_sandboxed_import(
    base_dir: &Path,
    rel: &str,
    line: usize,
) -> Result<PathBuf, XdError> {
    let parts = validate_import_rel_path(rel, line)?;
    #[cfg(target_arch = "wasm32")]
    {
        let _ = (base_dir, parts);
        Err(XdError::new(
            line,
            "filesystem imports are not supported on wasm32",
        ))
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let canon_base = std::fs::canonicalize(base_dir).map_err(|e| {
            XdError::new(line, format!("cannot resolve import base directory: {e}"))
        })?;
        let mut cur = canon_base.clone();
        for part in &parts {
            cur = std::fs::canonicalize(cur.join(part)).map_err(|e| {
                XdError::new(line, format!("cannot resolve import \"{rel}\": {e}"))
            })?;
            if !cur.starts_with(&canon_base) {
                return Err(XdError::new(
                    line,
                    format!(
                        "import path \"{rel}\" leaves the importing file's directory through a link"
                    ),
                ));
            }
        }
        if !cur.is_file() {
            return Err(XdError::new(
                line,
                format!("import path \"{rel}\" must name a regular file"),
            ));
        }
        Ok(cur)
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn load_recursive(
    canon_path: &Path,
    active: &mut Vec<PathBuf>,
    loaded: &mut HashSet<PathBuf>,
    out_stmts: &mut Vec<Stmt>,
) -> Result<(), XdError> {
    active.push(canon_path.to_path_buf());
    let text = std::fs::read_to_string(canon_path).map_err(|e| {
        XdError::new(
            0,
            format!("cannot read script '{}': {e}", canon_path.display()),
        )
    })?;
    let parsed = parse_script(&text)?;
    let base_dir = canon_path.parent().ok_or_else(|| {
        XdError::new(
            0,
            format!("script '{}' has no parent directory", canon_path.display()),
        )
    })?;

    for stmt in parsed.stmts {
        match stmt {
            Stmt::Import { path, line } => {
                let target = resolve_sandboxed_import(base_dir, &path, line)?;
                if active.iter().any(|p| p == &target) {
                    return Err(XdError::new(
                        line,
                        format!("import cycle detected involving \"{path}\""),
                    ));
                }
                if loaded.contains(&target) {
                    continue;
                }
                load_recursive(&target, active, loaded, out_stmts)?;
            }
            other => out_stmts.push(other),
        }
    }

    active.pop();
    loaded.insert(canon_path.to_path_buf());
    Ok(())
}

/// Load a `.xd` script from `entry_path`, recursively resolving sandboxed relative `import`s
/// with cycle detection and deduplication of already-imported files.
pub fn load_script_with_imports(entry_path: &Path) -> Result<Script, XdError> {
    #[cfg(target_arch = "wasm32")]
    {
        let _ = entry_path;
        Err(XdError::new(
            0,
            "filesystem imports are not supported on wasm32",
        ))
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let canon_entry = std::fs::canonicalize(entry_path).map_err(|e| {
            XdError::new(
                0,
                format!("cannot open script '{}': {e}", entry_path.display()),
            )
        })?;
        if !canon_entry.is_file() {
            return Err(XdError::new(
                0,
                format!(
                    "script path '{}' must name a regular file",
                    entry_path.display()
                ),
            ));
        }
        let mut active = Vec::new();
        let mut loaded = HashSet::new();
        let mut out_stmts = Vec::new();
        load_recursive(&canon_entry, &mut active, &mut loaded, &mut out_stmts)?;
        Ok(Script { stmts: out_stmts })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sandbox_rejects_traversal_absolute_and_windows_reserved_names() {
        for bad in [
            "",
            ".",
            "./",
            "sub/",
            "../secret.xd",
            "sub/../secret.xd",
            "/etc/passwd",
            "\\windows\\win.ini",
            "C:/secret.xd",
            "C:secret.xd",
            "CON.xd",
            "con",
            "PRN.xd",
            "AUX.xd",
            "NUL.xd",
            "COM1.xd",
            "COM9.xd",
            "LPT1.xd",
            "LPT9.xd",
            "sub/CON.xd",
            "lib/con .xd",
            "lib/foo ",
            "lib/bar.",
            "lib/a:b.xd",
        ] {
            assert!(
                validate_import_rel_path(bad, 1).is_err(),
                "sandbox must reject {bad:?}"
            );
        }
        assert_eq!(
            validate_import_rel_path("./lib/math.xd", 1).unwrap(),
            vec!["lib", "math.xd"]
        );
        assert_eq!(
            validate_import_rel_path("sub\\console.xd", 1).unwrap(),
            vec!["sub", "console.xd"]
        );
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn loads_diamond_imports_and_detects_cycles() {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let root = std::env::temp_dir().join(format!("pimp_xd_imports_test_{nanos}"));
        let sub = root.join("sub");
        std::fs::create_dir_all(&sub).unwrap();

        std::fs::write(
            sub.join("common.xd"),
            "program $add(x, y) { 0=[r] (x||r) (y||r) }\n",
        )
        .unwrap();
        std::fs::write(
            root.join("a.xd"),
            "import \"sub/common.xd\"\nfunction $inc(x) = $add(x, 1)\n",
        )
        .unwrap();
        std::fs::write(
            root.join("b.xd"),
            "import \"sub/common.xd\"\nfunction $inc2(x) = $add(x, 2)\n",
        )
        .unwrap();
        let main_path = root.join("main.xd");
        std::fs::write(
            &main_path,
            "import \"a.xd\"\nimport \"b.xd\"\n$inc($inc2(5))\n",
        )
        .unwrap();

        let script = load_script_with_imports(&main_path).unwrap();
        // common.xd must be deduplicated (only 1 ProgramRaw), plus $inc, $inc2, and final eval.
        assert_eq!(script.stmts.len(), 4);
        assert!(matches!(&script.stmts[0], Stmt::ProgramRaw { name, .. } if name == "$add"));
        assert!(matches!(&script.stmts[1], Stmt::Func(f) if f.name == "$inc"));
        assert!(matches!(&script.stmts[2], Stmt::Func(f) if f.name == "$inc2"));
        assert!(matches!(&script.stmts[3], Stmt::Eval { .. }));

        // Verify sandbox rejection via resolve_sandboxed_import too.
        assert!(resolve_sandboxed_import(&root, "../secret.xd", 1).is_err());
        assert!(resolve_sandboxed_import(&root, "CON.xd", 1).is_err());

        // Verify cycle detection.
        let c1 = root.join("c1.xd");
        let c2 = root.join("c2.xd");
        std::fs::write(&c1, "import \"c2.xd\"\n").unwrap();
        std::fs::write(&c2, "import \"c1.xd\"\n").unwrap();
        let err = load_script_with_imports(&c1).unwrap_err();
        assert!(err.message.contains("cycle"), "unexpected error: {err}");

        let _ = std::fs::remove_dir_all(&root);
    }
}

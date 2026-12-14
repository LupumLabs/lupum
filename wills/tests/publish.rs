//! Publishing merci.dev's output directory: the swap, the marker, the lock,
//! and recovery from an interrupted publish.
//!
//! A test binary of its own: a process another test spawns briefly shares
//! every descriptor open at that moment, the publish lock's included, which
//! these tests would read as a second publish.

use std::path::Path;

use wills::{RelPath, publish_site};

#[test]
fn a_case_only_rename_keeps_the_new_pages() {
    // On a case-insensitive filesystem the stale and the new path are one
    // file; on a case-sensitive one they are two. Either way the new page
    // stays.
    let out = std::env::temp_dir().join(format!("merci-case-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&out);
    let file = |path: &str, text: &str| (RelPath::new(path).unwrap(), text.to_owned());
    publish_site(&out, &[file("demo/index.html", "old")]).unwrap();
    publish_site(&out, &[file("Demo/index.html", "new")]).unwrap();
    let page = std::fs::read_to_string(out.join("Demo/index.html"));
    std::fs::remove_dir_all(&out).unwrap();
    assert_eq!(page.unwrap(), "new");
}

#[test]
fn publishing_replaces_only_a_directory_it_wrote() {
    let base = std::env::temp_dir().join(format!("merci-publish-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let file = |path: &str, text: &str| (RelPath::new(path).unwrap(), text.to_owned());
    let names = |dir: &Path| -> std::collections::BTreeSet<String> {
        std::fs::read_dir(dir)
            .unwrap()
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect()
    };

    // A directory merci did not write is refused, not replaced.
    let foreign = base.join("foreign");
    std::fs::create_dir_all(&foreign).unwrap();
    std::fs::write(foreign.join("CNAME"), "merci.dev").unwrap();
    assert!(publish_site(&foreign, &[file("index.html", "x")]).is_err());
    assert_eq!(names(&foreign), ["CNAME".to_owned()].into());

    // Its own directory holds exactly the latest render: retired pages and
    // files put there by hand go, and are reported.
    let out = base.join("site");
    publish_site(&out, &[file("index.html", "a"), file("p/index.html", "b")]).unwrap();
    std::fs::write(out.join("notes.txt"), "by hand").unwrap();
    let removed = publish_site(&out, &[file("index.html", "a2")]).unwrap();
    let removed: Vec<&str> = removed.iter().map(RelPath::as_str).collect();
    assert_eq!(removed, ["notes.txt", "p/index.html"]);
    assert_eq!(
        names(&out),
        [".merci-site", "index.html"].map(String::from).into()
    );
    assert_eq!(
        std::fs::read_to_string(out.join("index.html")).unwrap(),
        "a2"
    );

    // A publish already running holds the lock beside the directory.
    let held = std::fs::File::open(base.join(".site.merci-lock")).unwrap();
    held.lock().unwrap();
    assert!(publish_site(&out, &[file("index.html", "z")]).is_err());
    drop(held);

    // What an interrupted publish left beside it goes on the next one, but
    // only directories with merci's exact names that carry its marker.
    let leftover = |name: &str, marked: bool| {
        std::fs::create_dir_all(base.join(name).join("p")).unwrap();
        std::fs::write(base.join(name).join("p/index.html"), "old").unwrap();
        if marked {
            std::fs::write(base.join(name).join(".merci-site"), "").unwrap();
        }
    };
    leftover(".site.staging-1-0", true);
    leftover(".site.retired-1-1", true);
    leftover(".site.staging-backup", true);
    leftover(".site.staging-1-2", false);
    publish_site(&out, &[file("index.html", "a3")]).unwrap();
    assert_eq!(
        names(&base),
        [
            ".site.merci-lock",
            ".site.staging-1-2",
            ".site.staging-backup",
            "foreign",
            "site"
        ]
        .map(String::from)
        .into()
    );

    // A site moved aside by a swap that never finished comes back, and the
    // next publish replaces it as usual.
    std::fs::rename(&out, base.join(".site.retired-7-0")).unwrap();
    std::fs::write(base.join(".site.retired-7-0/old.html"), "old").unwrap();
    let removed = publish_site(&out, &[file("index.html", "a4")]).unwrap();
    let removed: Vec<&str> = removed.iter().map(RelPath::as_str).collect();
    assert_eq!(removed, ["old.html"]);
    assert!(!base.join(".site.retired-7-0").exists());

    // A spelling through `..` still replaces the same directory.
    publish_site(&base.join("site/../site"), &[file("index.html", "a5")]).unwrap();
    assert_eq!(
        std::fs::read_to_string(out.join("index.html")).unwrap(),
        "a5"
    );

    // Neither an empty path nor the marker's name, in any case, is published.
    assert!(publish_site(Path::new(""), &[file("index.html", "x")]).is_err());
    assert!(!Path::new("index.html").exists());
    for marker in [".merci-site", ".MERCI-SITE", ".Merci-Site"] {
        assert!(
            publish_site(&out, &[file(marker, "x")]).is_err(),
            "{marker}"
        );
    }

    // An output that is itself a link, however spelled, is refused.
    #[cfg(unix)]
    {
        let linked = base.join("linked");
        std::os::unix::fs::symlink(&out, &linked).unwrap();
        for spelling in [linked.clone(), base.join("linked/"), base.join("linked/.")] {
            assert!(
                publish_site(&spelling, &[file("index.html", "z")]).is_err(),
                "{}",
                spelling.display()
            );
        }
        assert_eq!(
            std::fs::read_to_string(out.join("index.html")).unwrap(),
            "a5"
        );
    }
    std::fs::remove_dir_all(&base).unwrap();
}

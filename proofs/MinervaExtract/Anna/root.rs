#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

#[path = "../../../anna/src/prefix.rs"]
mod prefix;

#[path = "../../../anna/src/first.rs"]
mod first;

#[path = "../../../anna/src/paths.rs"]
mod paths;

#[path = "../../../anna/src/utf8.rs"]
mod utf8;

#[path = "../../../anna/src/json.rs"]
mod json;

#[path = "../../../anna/src/binlog/geometry.rs"]
mod geometry;

#[path = "../../../anna/src/position.rs"]
mod position;

#[path = "../../../anna/src/binlog/control.rs"]
mod control;

#[path = "../../../anna/src/buffer.rs"]
mod buffer;

#[path = "../../../anna/src/lines/scan.rs"]
mod line;

#[path = "../../../anna/src/log/end.rs"]
mod tail;

#[path = "../../../anna/src/shape/overlap/common.rs"]
mod common;

#[path = "../../../anna/src/horizon/budget.rs"]
mod budget;

#[path = "../../../anna/src/horizon/classes.rs"]
mod classes;

#[path = "../../../anna/src/wire.rs"]
mod wire;

#[path = "../../../anna/src/shape/kind.rs"]
mod kind;

#[path = "../../../anna/src/shape/overlap/pair.rs"]
mod pair;

#[path = "../../../anna/src/shape/integer.rs"]
mod integer;

#[path = "../../../anna/src/shape/choice.rs"]
mod choice;

#[path = "../../../anna/src/shape/spelling.rs"]
mod spelling;

#[path = "../../../anna/src/binshape/limits.rs"]
mod limits;

#[path = "../../../anna/src/binshape/summary.rs"]
mod summary;

#[path = "../../../anna/src/shape/summary.rs"]
mod shape_summary;

#[path = "../../../anna/src/shape/read.rs"]
mod read;

#[path = "../../../anna/src/shape/overlap/table.rs"]
mod table;

#[path = "../../../anna/src/binshape/emit/boxes.rs"]
mod boxes;

#[path = "../../../anna/src/shape/emit/skip.rs"]
mod skip;

#[path = "../../../anna/src/binshape/scan/framing.rs"]
mod framing;

#[path = "../../../anna/src/binlog/bridge.rs"]
mod bridge;

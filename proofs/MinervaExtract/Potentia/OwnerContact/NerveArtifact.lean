import Potentia.OwnerContact.NerveFragment

/-! Generated from the pinned native wrapper and actual accessor bodies.
Normal-edge origins only; opaque calls and unwind execution remain outside. -/
namespace Potentia.OwnerContact.NerveArtifact

open Potentia.OwnerContact.NerveFragment

def production : Program where
  wrapper := [
    (.basic (.live 1372 0)),
    (.basic (.live 1373 3)),
    (.basic (.assign 1374 3 (.ref .map) (.borrow (.deref (.local (.ref .map) 1))))),
    (.basic (.live 1375 4)),
    (.basic (.assign 1376 4 (.ref .nerve) (.borrow (.deref (.local (.ref .nerve) 2))))),
    (.basic (.live 1377 5)),
    (.basic (.live 1378 6)),
    (.basic (.assign 1379 6 .raw (.raw (.deref (.mapSource (.deref (.local (.ref .map) 1))))))),
    (.basic (.live 1380 7)),
    (.basic (.live 1381 8)),
    (.basic (.live 1382 9)),
    (.basic (.live 1383 10)),
    (.basic (.live 1384 11)),
    (.basic (.assign 1385 11 (.ref .nerve) (.borrow (.deref (.local (.ref .nerve) 2))))),
    (.call 1389 10 (.ref .path) (.nervePath (.move 11)) [(.dead 1386 2), (.dead 1387 1), (.resume 1388)]),
    (.basic (.assign 1390 9 (.ref .path) (.borrow (.deref (.local (.ref .path) 10))))),
    (.basic (.dead 1391 11)),
    (.call 1395 8 (.ref .quiver) (.pathQuiv (.move 9)) [(.dead 1392 2), (.dead 1393 1), (.resume 1394)]),
    (.basic (.assign 1396 7 .raw (.raw (.deref (.local (.ref .quiver) 8))))),
    (.basic (.dead 1397 9)),
    (.call 1401 5 .bool (.ptrEq (.move 6) (.move 7)) [(.dead 1398 2), (.dead 1399 1), (.resume 1400)]),
    (.basic (.dead 1402 7)),
    (.basic (.dead 1403 6)),
    (.call 1407 0 .result (.checked (.move 3) (.move 4) (.move 5)) [(.dead 1404 2), (.dead 1405 1), (.resume 1406)]),
    (.basic (.dead 1408 10)),
    (.basic (.dead 1409 8)),
    (.basic (.dead 1410 5)),
    (.basic (.dead 1411 4)),
    (.basic (.dead 1412 3)),
    (.basic (.dead 1413 2)),
    (.basic (.dead 1414 1)),
    (.basic (.ret 1415))
  ]
  nervePath := [
    (.live 2295 0),
    (.live 2296 2),
    (.assign 2297 2 (.ref .path) (.borrow (.nervePath (.deref (.local (.ref .nerve) 1))))),
    (.assign 2298 0 (.ref .path) (.borrow (.deref (.local (.ref .path) 2)))),
    (.dead 2299 2),
    (.dead 2300 1),
    (.ret 2301)
  ]
  pathQuiv := [
    (.live 2302 0),
    (.assign 2303 0 (.ref .quiver) (.pathQuiv (.deref (.local (.ref .path) 1)))),
    (.dead 2304 1),
    (.ret 2305)
  ]

def frontier : Frontier where
  pathCall := 1389
  quivCall := 1395
  comparisonCall := 1401
  helperCall := 1407

theorem production_check : check production frontier = true := by
  decide

theorem production_contact : Contact production frontier :=
  (check_iff production frontier).mp production_check

end Potentia.OwnerContact.NerveArtifact

/-- info: 'Potentia.OwnerContact.NerveArtifact.production' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveArtifact.production

/-- info: 'Potentia.OwnerContact.NerveArtifact.frontier' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveArtifact.frontier

/-- info: 'Potentia.OwnerContact.NerveArtifact.production_check' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveArtifact.production_check

/-- info: 'Potentia.OwnerContact.NerveArtifact.production_contact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveArtifact.production_contact

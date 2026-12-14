import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionRelaxation

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion

/-- The necessary conditions on feasible deletions in a ten-name context. -/
abbrev Relaxation := Deletion.Relaxation (names := 10) 6

namespace Relaxation

export Deletion.Relaxation (mk empty union allowed hits)

end Relaxation

/-- The subset represented by the low ten bits of a mask. -/
abbrev decodeMask := Deletion.decodeMask (names := 10)

/-- The empty mask is allowed. The other masks must avoid residues zero and five. -/
abbrev allowed := Deletion.allowed (names := 10)

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion

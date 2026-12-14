import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionRelaxation

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion

/-- The necessary conditions on feasible deletions in an eleven-name context. -/
abbrev Relaxation := Deletion.Relaxation (names := 11) 7

namespace Relaxation

export Deletion.Relaxation (mk empty union allowed hits)

end Relaxation

/-- The subset represented by the low eleven bits of a mask. -/
abbrev decodeMask := Deletion.decodeMask (names := 11)

/-- The empty mask is allowed. The other masks must avoid residues zero and five. -/
abbrev allowed := Deletion.allowed (names := 11)

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion

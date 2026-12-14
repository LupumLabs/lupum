/- Shared external carriers for the extracted `DotFun::insert` proof.

   Dot's nonzero counter reuses the executable scalar carrier already audited
   by the Span lane. DotFun's entries reuse the list-backed BTreeMap carrier
   already audited by the VersionVector lane. This file introduces no new
   external type assumption. -/
import Span.TypesExternal
import VersionVector.TypesExternal

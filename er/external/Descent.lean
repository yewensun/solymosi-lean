import Geometry
import ER.RowWitness

namespace ER.Project04

theorem descendGT : DescendGT := by
  intro k F L K _ _ _ _ _ _ _ _ _ _ j fg gen tr gt
  exact w803620.Top.w444100 k F L K j fg ⟨gen,tr⟩ gt

#print axioms descendGT

end ER.Project04

import ER.GeometryTools
import ER.EquationsList
import GeoLimit
import GeoSpecial

namespace ER.Project04
open w803620

theorem restrictGT : RestrictGT := by
  intro k F L K _ _ _ _ _ _ _ _ _ _ j
  exact w803620.Top.w180897 k F L K j

theorem towerGT : TowerGT := w803620.Top.w705340

theorem specialGT : SpecialGT := by
  intro k F L _ _ _ _ _ _ _ _ fg tr O S _ _ φ sj lo c hv ht gt
  obtain ⟨t, ht'⟩ := hv
  obtain ⟨-, n, w, -, -, -, hw, -⟩ := id gt
  obtain ⟨u, y, bu, hy⟩ := w803620.w142994.w218721 φ sj c lo tr ht' ht hw
  exact w803620.Top.w994682 k F L S Unit (Fin n) u y () O φ (fun j => (j.2 rfl).elim)
    fg bu hy sj lo c (fun j => (j.2 rfl).elim) (w803620.w142994.ext w803620.Top.w180897 _ gt)

end ER.Project04

module
public import StrictTangentTorus16
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone
variable {q n m:ℕ}
/-- Support of the valued Chow complex, tested at a point by the explicit
finite bank of its actual initial hyperplane-incidence coordinates. -/
def valuedSupport (V:HExp q (n+1) m) (c:Vec m) (ord:Fin m→ℝ):Set (Space n):=
  {w|(toricSupport V (inCoeff c (fun i=>ord i+costDir V w i))).Nonempty}

theorem cost_add_smul (V:HExp q (n+1) m) (w u:Space n) (t:ℝ) (i:Fin m):
    costDir V (w+t • u) i=costDir V w i+t*costDir V u i:=by
  simp only [costDir,←qrow_apply,map_add,map_smul,smul_eq_mul]

/-- At any point of a valued cell, every true inward direction belongs to the
ordinary Laurent-relation fan of its toric initial. Includes a point on a face
of any codimension, and does not assume a structure theorem for initial fans. -/
theorem valued_tangent (V:HExp q (n+1) m) (inj:Function.Injective V) (c:Vec m) (ord:Fin m→ℝ)
    (P:Tropical.Cell (Space n)) (all:P.carrier⊆valuedSupport V c ord) (w:Space n) (hw:w∈P.carrier)
    (complete:incidenceComplete V (inCoeff c (fun i=>ord i+costDir V w i)))
    (nz:inCoeff c (fun i=>ord i+costDir V w i)≠0) (u:Space n) (hu:u∈P.S) (inwards:∀j,P.active w j→P.a j u≤0):
    u∈Trop (toricSupport V (inCoeff c (fun i=>ord i+costDir V w i))) := by
  apply face_tropical V inj nz complete
  obtain ⟨t,cell,idn⟩:=((P.ray ‹w∈P.carrier› hu inwards).and (lex_initial c (fun i=>ord i+costDir V w i) (costDir V u))).exists
  have pt:=all cell
  change (toricSupport V (inCoeff c (fun i=>ord i+costDir V (w+t • u) i))).Nonempty at pt
  rw [←idn];convert pt using 3
  funext i;rw [cost_add_smul];ring
end EAC.ResultI.Phase15
end

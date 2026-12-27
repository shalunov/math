import TripleProfile16410
import InternalOmissionReduction16410
/-! Internal proof of the small-receiver central omission input.
All graph labels, maps, products, cyclic powers, supports and group codes
are in the original ZFCModel. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410
open ZFCModel Modulus Vec Vec.Triple
universe u
variable {M : ZFCModel.{u}} {P : Modulus M} {θ : M.obj} {E : Axes P θ}

namespace Vec.Realizes
variable (J : Realizes E)

def point (a : Triple E) : Point J.G := ⟨a.code,J.carrier.on a⟩

theorem map_mul (a b : Triple E) : J.point (a*b)=J.point a*J.point b :=
  Point.ext (J.mul a b).symm

theorem incident {D A} (l : ∀ i, M.mem i D → E.L.has (row P θ A i)) :
    Incidence J.G (J.point (center E 1)) D θ A := by
  let axis := fun i (h : M.mem i D) =>
    (⟨row P θ A i,0,0,l i h,E.R.zero⟩ : Triple E)
  obtain ⟨u,k,s⟩ := M.func D J.G.carrier (fun i => encode (row P θ A i) 0 0)
    (by unfold encode; have a := row_def P θ A; vec16410)
    (fun i h => J.carrier.on (axis i h))
  obtain ⟨v,m,r⟩ := J.col_codes
  refine ⟨u,v,k,m,?_⟩
  intro i j p q x y t w
  have hx : x=J.point (axis i p) := Point.ext (t.trans (s i p))
  have hy : y=J.point (column E j q) := Point.ext (w.trans (r j q))
  subst x y
  rw [←J.map_mul,←J.map_mul,←J.map_mul]
  have right : column E j q * axis i p =
      (⟨row P θ A i,evalCol P θ j,0,l _ p,E.col _ q⟩ : Triple E) := by
    apply Triple.ext
    · exact zero_add _
    · exact add_zero _
    · change (0:P.R)+0+(0 : Dual P θ).atI (0 : Vec P θ).code=0
      rw [zero_at (0 : Vec P θ).valid,zero_add,zero_add]
  rw [right]
  have left : axis i p * column E j q =
      (⟨row P θ A i,evalCol P θ j,bit P (M.atPair A i j),l _ p,E.col _ q⟩ : Triple E) := by
    apply Triple.ext
    · exact add_zero _
    · exact zero_add _
    · change (0:P.R)+0+(evalCol P θ j).atI (row P θ A i).code=_
      rw [zero_add,zero_add,col_at,row_at _ _ _ q]
  rw [left]
  constructor
  · intro e
    rw [bit_pos _ e]
    apply congrArg J.point
    apply Triple.ext
    · exact (zero_add _).symm
    · exact (zero_add _).symm
    · change (1:P.R)=1+0+(evalCol P θ j).atI (0 : Vec P θ).code
      rw [col_at,zero_at q,add_zero,add_zero]
  · intro e
    rw [bit_neg _ e]
end Vec.Realizes

theorem internal_incidence_groups (M : ZFCModel.{u}) : IncidenceGroups M := by
  intro θ p D A h hp d _
  obtain ⟨P,rfl⟩ := prime_modulus hp
  obtain ⟨E,l⟩ := axes P h d A
  obtain ⟨J⟩ := realize E h
  refine ⟨J.G,J.profile hp,J.point (center E 1),J.central 1,?_,J.unit_power _,J.incident l⟩
  intro e
  have eq : (center E 1).code=J.G.id := congrArg Point.v e
  exact center_ne E (Triple.inj (eq.trans J.unit))

theorem internal_central_omission (M : ZFCModel.{u}) : CentralOmission M :=
  central_of_incidence (internal_incidence_groups M)

theorem internal_negative_sources (M : ZFCModel.{u}) : NegativeSources M :=
  negativeSources_of_central M (internal_central_omission M)

theorem internal_omission_and_negatives (M : ZFCModel.{u})
    (c : M.Equinum (M.power M.omega) M.K) :
    ContinuumOmission M ∧ ¬ AbstractAtK M ∧ ¬ MetrizableSINAtK M :=
  extension_negative (internal_central_omission M) c
end IU16410

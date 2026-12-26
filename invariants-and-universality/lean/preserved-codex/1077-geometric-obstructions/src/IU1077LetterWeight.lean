import IU1077FirstRank
import IU1077SecondKind
set_option autoImplicit false
namespace IU1077.Graded
noncomputable section
open Presentation Function Subgroup

def proj (i : Fin 2) : F₂ →* Multiplicative ℤ :=
  FreeGroup.lift (fun j => if j = i then Multiplicative.ofAdd 1 else 1)
theorem proj_of (i j : Fin 2) : proj i (FreeGroup.of j) =
    if j = i then Multiplicative.ofAdd 1 else 1 := FreeGroup.lift_apply_of

def wt (i : Fin 2) (w : Word) : ℤ := (proj i (spell w)).toAdd
def negs (i : Fin 2) (m : ℕ) : Word := List.replicate m (i,false)
theorem wt_cons (i j : Fin 2) (s : Bool) (w : Word) :
    wt i ((j,s)::w) = (if j = i then if s then (1:ℤ) else -1 else 0) + wt i w := by
  have hw := spell_append [(j,s)] w
  change spell ((j,s)::w) = _ at hw
  unfold wt
  rw [hw,map_mul,toAdd_mul]
  cases s
  · change (proj i (FreeGroup.of j)⁻¹).toAdd + _ = _
    rw [map_inv,proj_of]
    split <;> rfl
  change (proj i (FreeGroup.of j)).toAdd + _ = _
  rw [proj_of]
  split <;> rfl

theorem wt_nil (i : Fin 2) : wt i [] = 0 := by
  change (proj i 1).toAdd = _
  rw [map_one,toAdd_one]

theorem wt_negs (i : Fin 2) (m : ℕ) : wt i (negs i m) = -(m:ℤ) := by
  induction m with
  | zero => exact wt_nil i
  | succ m ih =>
    rw [negs,List.replicate_succ,wt_cons,ite_eq_left rfl]
    change -1 + wt i (negs i m) = _
    omega

theorem wt_bound (i : Fin 2) (w : Word) :
    -(w.length:ℤ) ≤ wt i w ∧ (wt i w = -(w.length:ℤ) → w = negs i w.length) := by
  induction w with
  | nil => rw [wt_nil]; exact ⟨le_rfl,fun _ => rfl⟩
  | cons a w ih =>
    rcases a with ⟨j,s⟩
    rw [wt_cons,List.length_cons]
    rcases ih with ⟨hb,he⟩
    by_cases h : j = i
    · subst j
      cases s
      · simp only [ite_true,Bool.false_eq_true,ite_false]
        exact ⟨by omega,fun hn => by
          simpa only [negs,List.replicate_succ,List.cons.injEq,true_and] using he (by omega)⟩
      simp only [ite_true]
      omega
    rw [ite_eq_right h]
    omega

theorem projection_conj {u v : F₂} (i : Fin 2) (h : IsConj u v) :
    proj i u = proj i v := by
  obtain ⟨x,hx⟩ := isConj_iff.mp h
  rw [← hx,map_mul,map_mul,map_inv,mul_comm (proj i x),mul_inv_cancel_right]

namespace Parameters
variable (P : Parameters)

theorem rank_one (i : Fin 2) :
    ∃ A ∈ periods (P.q 0) 1, proj i (spell A) = 1 := by
  let j : Fin 2 := if i = 0 then 1 else 0
  have hj : j ≠ i := by unfold j; split <;> omega
  let w : Word := [(j,true)]
  have hc : primitiveAt (P.q 0) 1 w := by
    refine ⟨rfl,?_⟩
    intro z hz m h
    have hnil : z = [] := List.length_eq_zero_iff.mp (by omega)
    subst z
    have h0 : value (P.q 0) [] = 1 := map_one _
    rw [h0,one_zpow] at h
    have ht : FreeGroup.of j = (1:F₂) :=
      P.initial_inj (by rw [map_one]; exact isConj_one_left.mp h)
    have hh := congrArg (proj j) ht
    rw [proj_of,ite_eq_left rfl,map_one (proj j)] at hh
    exact (by decide : (1:ℤ) ≠ 0) (congrArg (fun a : Multiplicative ℤ => a.toAdd) hh)
  obtain ⟨A,ha,hc⟩ := period_cover _ hc
  have aux (z : F₂) (hz : IsConj (value (P.q 0) w) (P.q 0 z)) : proj i z = 1 := by
    obtain ⟨g,hg⟩ := isConj_iff.mp hz
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (P.kernel (P.catalog 0)) g
    have he : IsConj (FreeGroup.of j) z := isConj_iff.mpr
      ⟨u,P.initial_inj (by rw [map_mul,map_mul,map_inv]; exact hg)⟩
    rw [← projection_conj i he,proj_of,ite_eq_right hj]
  refine ⟨A,ha,?_⟩
  rcases hc with h|h
  · exact aux _ h
  have hv := aux (spell A)⁻¹ (by rw [map_inv]; exact h)
  rwa [map_inv,inv_eq_one] at hv

end Parameters
end
end IU1077.Graded

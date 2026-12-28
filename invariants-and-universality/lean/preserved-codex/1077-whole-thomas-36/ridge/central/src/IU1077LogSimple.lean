import IU1077ProtectedGraph
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable (q : ℕ → Inquiry) (onto : Surjective q)
include onto

theorem log_centralizer {x y : Seed} (ne : (levels q).toLimit x ≠ 1)
    (c : Commute ((levels q).toLimit y) ((levels q).toLimit x)) :
    (levels q).toLimit y ∈ zpowers ((levels q).toLimit x) := by
  let T := levels q
  have e : T.toLimit (y*x) = T.toLimit (x*y) := by rw [map_mul,map_mul]; exact c
  obtain ⟨i,m⟩ := T.eventually_eq.mp e
  obtain ⟨j,f⟩ := log_torsion q onto x
  let n := max i j
  let p := T.atStage n
  have nx : p x ≠ 1 := fun h => ne ((congrArg (T.finish n) h).trans (map_one _))
  have fx : IsOfFinOrder (p x) := (T.push (le_max_right i j)).isOfFinOrder f
  have u : p (y*x) = p (x*y) := congrArg (T.push (le_max_left i j)) m
  rw [map_mul,map_mul] at u
  have b : p y ∈ zpowers (p x) := old_normalizer (pages q n).ready nx fx (p y) (by
    change MulAut.conj (p y) (p x) ∈ zpowers (p x)
    rw [MulAut.conj_apply,u,mul_inv_cancel_right]; exact mem_zpowers _)
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp b
  exact mem_zpowers_iff.mpr ⟨k,by
    change T.finish n (p x) ^ k = T.finish n (p y)
    rw [← map_zpow,hk]⟩

theorem log_quasi : QuasiFinite (levels q).Limit := by
  intro H hp
  by_cases bot : H = ⊥
  · rw [bot]; infer_instance
  let T := levels q
  have onto' : Surjective T.toLimit := QuotientGroup.mk'_surjective _
  obtain ⟨⟨g,hg⟩,ng⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp bot
  obtain ⟨x,rfl⟩ := onto' g
  have nx : T.toLimit x ≠ 1 := fun h => ng (Subtype.ext h)
  have sub : H ≤ zpowers (T.toLimit x) := by
    intro v hv
    obtain ⟨y,rfl⟩ := onto' v
    apply log_centralizer q onto nx
    by_contra ne
    apply hp
    apply H.eq_top_iff'.mpr
    intro w
    obtain ⟨s,rfl⟩ := onto' w
    obtain ⟨u,hu,e⟩ := (log_pair q onto x y s).resolve_left ne
    have b : closure ({x,y} : Set Seed) ≤ H.comap T.toLimit :=
      (closure_le _).mpr (by rintro a (rfl|k); exact hg; rw [Set.mem_singleton_iff.mp k]; exact hv)
    exact e ▸ (show T.toLimit u ∈ H from b hu)
  obtain ⟨i,fi⟩ := log_torsion q onto x
  have fx : IsOfFinOrder (T.toLimit x) := (T.finish i).isOfFinOrder fi
  exact Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp fx.finite_zpowers).subset sub)

end
end IU1077.Cap.Filling

module
public import JointGroupsTableTensorExact
public import Mathlib.Tactic.Abel

@[expose] public section
open scoped Cardinal DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def formSwap {A D : Type u} [AddCommGroup A] [AddCommGroup D] (t : A →+ A →+ D) : A →+ A →+ D where
  toFun y := {toFun := fun x => t x y, map_zero' := by simp, map_add' := by intros; simp}
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

theorem alternating_skew {A D : Type u} [AddCommGroup A] [AddCommGroup D]
    (c : A →+ A →+ D) (hc : ∀ x, c x x = 0) (x y : A) : c y x = - c x y := by
  have h := hc (x+y)
  simp only [map_add,AddMonoidHom.add_apply,hc,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem split_alternating_cyclicSum {I K D : Type u} [DecidableEq I] [LinearOrder K] [AddCommGroup D]
    (o : I ↪ K) (n : I → ℕ)
    (c : (⨁ i, IntCyclic (n i)) →+ (⨁ i, IntCyclic (n i)) →+ D)
    (hc : ∀ x, c x x = 0) :
    ∃ t : (⨁ i, IntCyclic (n i)) →+ (⨁ i, IntCyclic (n i)) →+ D, t - formSwap t = c := by
  let v (i : I) := DirectSum.of (fun i => IntCyclic (n i)) i (intCyclicOne (n i))
  have hk (i : I) : (n i : ℤ) • v i = 0 := by
    change (n i : ℤ) • DirectSum.of (fun k : I => IntCyclic (n k)) i (intCyclicOne (n i)) = 0
    rw [← map_zsmul,intCyclicOne_annihilated,map_zero]
  let w (i j : I) := if o i < o j then c (v i) (v j) else 0
  let t := formsOnCyclicSums n n w
  have hw (i j : I) : t (v i) (v j) = w i j := by
    change t (DirectSum.of (fun k : I => IntCyclic (n k)) i (intCyclicOne (n i))) (DirectSum.of (fun k : I => IntCyclic (n k)) j (intCyclicOne (n j))) = _
    rw [formsOnCyclicSums_generator]
    have h₁ : (n i : ℤ) • c (v i) (v j) = 0 := by
      rw [← AddMonoidHom.zsmul_apply,← map_zsmul,hk,map_zero]
      rfl
    have h₂ : (n j : ℤ) • c (v i) (v j) = 0 := by rw [← map_zsmul,hk,map_zero]
    by_cases hh : o i < o j
    · simp [clippedValue,w,hh,h₁,h₂]
    · simp [clippedValue,w,hh]
  refine ⟨t,?_⟩
  apply cyclicSums_form_ext n n
  intro i j
  change t (v i) (v j) - t (v j) (v i) = c (v i) (v j)
  rw [hw,hw]
  rcases lt_trichotomy (o i) (o j) with h | h | h
  · simp [w,h,not_lt_of_gt h]
  · obtain rfl := o.injective h
    simp [w,hc]
  · simp [w,h,not_lt_of_gt h,alternating_skew c hc (v i) (v j)]

theorem StageCyclicPresentation.split_alternating_level {A D : Type u}
    [AddCommGroup A] [AddCommGroup D] {S : AdditiveStages A} {a : Cardinal.{u}}
    (Q : StageCyclicPresentation A S a) (c : A →+ A →+ D) (hc : ∀ x, c x x = 0) (n : ℕ) :
    ∃ t : S.level n →+ S.level n →+ D, ∀ x y : S.level n, t x y - t y x = c x.val y.val := by
  classical
  let e := (S.level n).subtype.comp (Q.iso n).toAddMonoidHom
  let cn := formPullback e e c
  have hcn (x) : cn x x = 0 := hc (e x)
  obtain ⟨t,ht⟩ := split_alternating_cyclicSum (toOrdinalSlots (Q.small n)) (Q.ord n) cn hcn
  let f := (Q.iso n).symm.toAddMonoidHom
  refine ⟨formPullback f f t,fun x y => ?_⟩
  have h := congrArg (fun w => w (f x) (f y)) ht
  change t (f x) (f y) - t (f y) (f x) = c (e (f x)) (e (f y)) at h
  change t (f x) (f y) - t (f y) (f x) = c x.val y.val
  have he (a : S.level n) : e (f a) = a.val :=
    congrArg Subtype.val ((Q.iso n).apply_symm_apply a)
  rwa [he,he] at h

#print axioms StageCyclicPresentation.split_alternating_level
end
end IU.Root.Ch17.JointGroups

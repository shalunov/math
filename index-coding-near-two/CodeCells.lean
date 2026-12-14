module

public import Uncertainty
public import Packing
public import Mathlib.Tactic.LinearCombination

/-! Uniform-message broadcast entropy and its polymatroid inequalities. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Index
open Real Finset
open scoped Classical
variable {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
  [Fintype B] [Nonempty B] {G : Graph I}

namespace Code
variable (C : (I → A) → B)

def cells (s : Finset I) : Cells (I → A) where
  box x := univ.filter (fun y => C x = C y ∧ ∀ i ∉ s, x i = y i)
  refl x := by simp
  equal := by
    intro x y h
    obtain ⟨_,hc,hxy⟩ := mem_filter.mp h
    ext z
    simp only [mem_filter,mem_univ,true_and]
    rw [hc]
    constructor
    · rintro ⟨he,hy⟩
      exact ⟨he,fun i hi => (hxy i hi).trans (hy i hi)⟩
    · rintro ⟨he,hx⟩
      exact ⟨he,fun i hi => (hxy i hi).symm.trans (hx i hi)⟩

lemma mem {s : Finset I} {x y : I → A} : y ∈ (cells C s).box x ↔
    C x = C y ∧ ∀ i ∉ s, x i = y i := by simp only [cells,mem_filter,mem_univ,true_and]

lemma nesting {s t : Finset I} (hst : s ⊆ t) (x : I → A) :
    (cells C s).box x ⊆ (cells C t).box x := by
  intro y h
  obtain ⟨h₁,h₂⟩ := (mem C).mp h
  exact (mem C).mpr ⟨h₁,fun i hi => h₂ i (mt (@hst i) hi)⟩

def amount (I A : Type*) [Fintype I] [DecidableEq I] [Fintype A] : ℝ :=
  (Fintype.card (I → A):ℝ)*Real.log (Fintype.card A)
def info (s : Finset I) := (s.card:ℝ)*amount I A - (cells C s).uncertainty

lemma empty : info C ∅ = 0 := by
  have he (x : I → A) : (cells C ∅).box x = {x} := by
    ext y
    rw [mem C,mem_singleton]
    exact ⟨fun h => (funext (fun i => h.2 i (notMem_empty i))).symm, by rintro rfl; simp⟩
  simp [info,Cells.uncertainty,Cells.count,he]

lemma monotone {s t : Finset I} (h : s ⊆ t) : info C s ≤ info C t := by
  let r := t \ s
  let g (x : I → A) (i : (r:Finset I)) := x i
  have he : (cells C t).uncertainty ≤ (cells C s).uncertainty +
      (Fintype.card (I → A):ℝ) * Real.log (Fintype.card (r → A)) := by
    apply Cells.refine_by_label _ _ g
    intro x y hxy hlabel
    obtain ⟨hc,hs⟩ := (mem C).mp hxy
    apply (mem C).mpr
    refine ⟨hc,fun i hi => ?_⟩
    by_cases ht : i ∈ t
    · exact congrFun hlabel ⟨i,mem_sdiff.mpr ⟨ht,hi⟩⟩
    · exact hs i ht
  rw [Fintype.card_fun (α:=↥r),Fintype.card_coe,Nat.cast_pow,log_pow] at he
  have hf : (r.card:ℝ) = (t.card:ℝ) - s.card := by
    rw [show r = t \ s from rfl,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]
  rw [hf] at he
  unfold info amount
  linear_combination he

lemma submodular (s t : Finset I) :
    info C (s ∪ t) + info C (s ∩ t) ≤ info C s + info C t := by
  have he := Cells.super (cells C s) (cells C t) (cells C (s ∪ t)) (cells C (s ∩ t))
    (nesting C subset_union_left)
    (nesting C subset_union_right) (by
      intro x y h k
      obtain ⟨he,hs⟩ := (mem C).mp h
      obtain ⟨_,ht⟩ := (mem C).mp k
      refine (mem C).mpr ⟨he,fun i hi => ?_⟩
      by_cases hx : i ∈ s
      · exact ht i (fun hy => hi (mem_inter.mpr ⟨hx,hy⟩))
      · exact hs i hx)
  have hx : ((s ∪ t).card:ℝ) + (s ∩ t).card = (s.card:ℝ) + t.card := by
    exact_mod_cast card_union_add_card_inter s t
  unfold info
  linarith [congrArg (fun z => z * amount I A) hx]

lemma isolated (hC : Valid G C) {i : I} {s : Finset I} (hi : i ∉ s)
    (h : ∀ j ∈ s, ¬ G.knows i j) : info C (insert i s) = info C s + amount I A := by
  have he (x : I → A) : (cells C (insert i s)).box x = (cells C s).box x := by
    refine Subset.antisymm ?_ (nesting C (subset_insert _ _) x)
    intro y hy
    obtain ⟨hc,hs⟩ := (mem C).mp hy
    refine (mem C).mpr ⟨hc,fun j hj => ?_⟩
    by_cases hji : j = i
    · subst j
      exact hC i x y hc (fun k hk => hs k (by
        intro ht
        rcases mem_insert.mp ht with rfl|ht
        · exact G.irrefl _ hk
        · exact h k ht hk))
    · exact hs _ (by simp [hji,hj])
  simp only [info,Cells.uncertainty,Cells.count,he,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  ring

lemma cost (s : Finset I) : info C s ≤
    (Fintype.card (I → A):ℝ) * Real.log (Fintype.card B) := by
  let g (x : I → A) : B × (↥(sᶜ : Finset I) → A) := (C x,fun i => x i)
  have h := (cells C s).cap g (fun x y hxy => by
    obtain ⟨hc,hs⟩ := Prod.mk.inj hxy
    exact (mem C).mpr ⟨hc,fun i hi => congrFun hs ⟨i,mem_compl.mpr hi⟩⟩)
  have ha : (Fintype.card A:ℝ) ≠ 0 := by positivity
  have hb : (Fintype.card B:ℝ) ≠ 0 := by positivity
  have hp : Real.log (Fintype.card (I → A)) = (Fintype.card I:ℝ)*Real.log (Fintype.card A) := by
    rw [Fintype.card_fun,Nat.cast_pow,Real.log_pow]
  rw [hp,Fintype.card_prod,Fintype.card_fun (α:=↥(sᶜ : Finset I)),Fintype.card_coe,
     Nat.cast_mul,Nat.cast_pow,Real.log_mul hb (pow_ne_zero _ ha),Real.log_pow,
     card_compl,Nat.cast_sub (card_le_univ s)] at h
  unfold info amount
  linear_combination h

end Code
end Index

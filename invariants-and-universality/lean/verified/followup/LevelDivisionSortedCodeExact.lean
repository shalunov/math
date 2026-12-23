module
public import LevelDivisionFactorialExact
public import Mathlib.Data.Finset.Sort

@[expose] public section
universe u v

namespace InvariantsUniversality.LevelDivision.Code
open scoped BigOperators
noncomputable section

abbrev Raw (X : Type u) (C : Type v) := ℕ × (ℕ → X × C)

def Valid {X : Type u} {C : Type v} [Preorder X] [Inhabited X] [Zero C] (p : Raw X C) : Prop :=
  StrictMono (fun i : Fin p.1 => (p.2 i.val).1) ∧
    (∀ i : Fin p.1, (p.2 i.val).2 ≠ 0) ∧ ∀ i : ℕ, p.1 ≤ i → p.2 i = (default, 0)

abbrev Canonical (X : Type u) (C : Type v) [Preorder X] [Inhabited X] [Zero C] :=
  {p : Raw X C // Valid p}

def pack {X : Type u} {C : Type v} [AddCommMonoid C] (p : Raw X C) : X →₀ C :=
  ∑ i : Fin p.1, Finsupp.single (p.2 i.val).1 (p.2 i.val).2

theorem pack_apply {X : Type u} {C : Type v} [AddCommMonoid C] [DecidableEq X] (p : Raw X C) (z : X) :
    pack p z = ∑ i : Fin p.1, if (p.2 i.val).1 = z then (p.2 i.val).2 else 0 := by
  classical
  rw [pack, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.single_apply]

theorem pack_eval_visible {X : Type u} {C : Type v} [LinearOrder X] [Inhabited X] [AddCommMonoid C]
    {p : Raw X C} (hp : Valid p) (i : Fin p.1) :
    pack p (p.2 i.val).1 = (p.2 i.val).2 := by
  classical
  rw [pack_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right (fun h => hji (hp.1.injective h))
  · simp

theorem pack_eval_not_visible {X : Type u} {C : Type v} [AddCommMonoid C]
    {p : Raw X C} {z : X} (h : ¬ ∃ i : Fin p.1, (p.2 i.val).1 = z) :
    pack p z = 0 := by
  classical
  rw [pack_apply]
  exact Finset.sum_eq_zero (fun i _ => ite_eq_right (fun hi => h ⟨i, hi⟩))

theorem pack_support_visible {X : Type u} {C : Type v}
    [LinearOrder X] [Inhabited X] [AddCommMonoid C] {p : Raw X C} (hp : Valid p) :
    (pack p).support = Finset.univ.image (fun i : Fin p.1 => (p.2 i.val).1) := by
  classical
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finsupp.mem_support_iff]
  constructor
  · intro hz
    by_contra! hn
    exact hz (pack_eval_not_visible (fun ⟨i, hi⟩ => hn i hi))
  · rintro ⟨i, rfl⟩
    rw [pack_eval_visible hp]
    exact hp.2.1 i

theorem pack_support_card {X : Type u} {C : Type v}
    [LinearOrder X] [Inhabited X] [AddCommMonoid C] {p : Raw X C} (hp : Valid p) :
    (pack p).support.card = p.1 := by
  classical
  rw [pack_support_visible hp, Finset.card_image_of_injective _ hp.1.injective]
  simp

theorem strictly_sorted_unique {X : Type u} [LinearOrder X] {n : ℕ} (f g : Fin n → X)
    (hf : StrictMono f) (hg : StrictMono g) (he : Set.range f = Set.range g) : f = g := by
  classical
  by_contra h
  have hb : {i : Fin n | f i ≠ g i}.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨i, hi⟩
  obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (α := Fin n) (r := (· < ·))
    WellFoundedRelation.wf {i : Fin n | f i ≠ g i} hb
  have hat (j : Fin n) (hj : j < i) : f j = g j :=
    Classical.byContradiction (fun h => hmin j h hj)
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hr : f i ∈ Set.range g := he ▸ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hr
    have hj' : j < i := hg.lt_iff_lt.mp (hj.symm ▸ hlt)
    exact (hf hj').ne ((hat j hj').trans hj)
  · have hr : g i ∈ Set.range f := he.symm ▸ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hr
    have hj' : j < i := hf.lt_iff_lt.mp (hj.symm ▸ hgt)
    exact (hg hj').ne ((hat j hj').symm.trans hj)

theorem canonical_pack_injective {X : Type u} {C : Type v}
    [LinearOrder X] [Inhabited X] [AddCommMonoid C] :
    Function.Injective (fun p : Canonical X C => pack p.val) := by
  rintro ⟨⟨n, p⟩, hp⟩ ⟨⟨m, q⟩, hq⟩ h
  apply Subtype.ext
  have hnm : n = m := (pack_support_card hp).symm.trans
    ((congrArg (fun f : X →₀ C => f.support.card) h).trans (pack_support_card hq))
  subst m
  change pack (n, p) = pack (n, q) at h
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i < n
  · let j : Fin n := ⟨i, hi⟩
    let pf (j : Fin n) := (p j.val).1
    let qf (j : Fin n) := (q j.val).1
    have hr : Set.range pf = Set.range qf := by
      ext z
      have eh := congrArg (fun f : X →₀ C => f.support) h
      rw [pack_support_visible hp, pack_support_visible hq] at eh
      change Finset.univ.image pf = Finset.univ.image qf at eh
      have hh : z ∈ Finset.univ.image pf ↔ z ∈ Finset.univ.image qf := by rw [eh]
      simpa only [Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and] using hh
    have hidx : pf j = qf j := congrFun (strictly_sorted_unique pf qf hp.1 hq.1 hr) j
    refine Prod.ext hidx ?_
    exact ((pack_eval_visible hp j).symm.trans (by change pack (n,p) (pf j) = pack (n,q) (qf j); rw [h, hidx]) :
      (p j.val).2 = pack (n, q) (qf j)).trans (pack_eval_visible hq j)
  · exact (hp.2.2 i (Nat.le_of_not_gt hi)).trans (hq.2.2 i (Nat.le_of_not_gt hi)).symm

theorem canonical_pack_surjective {X : Type u} {C : Type v}
    [LinearOrder X] [Inhabited X] [AddCommMonoid C] :
    Function.Surjective (fun p : Canonical X C => pack p.val) := by
  classical
  intro f
  let n := f.support.card
  let e := f.support.orderIsoOfFin (rfl : f.support.card = n)
  let a (i : ℕ) : X × C := if hi : i < n then
    let x := (e ⟨i, hi⟩).val
    (x, f x) else (default, 0)
  have ha (i : Fin n) : a i.val = ((e i).val, f (e i).val) := by
    simp [a, i.isLt]
  have valid : Valid (n, a) := by
    change StrictMono (fun i : Fin n => (a i.val).1) ∧
      (∀ i : Fin n, (a i.val).2 ≠ 0) ∧ ∀ i : ℕ, n ≤ i → a i = (default, 0)
    refine ⟨fun _ _ hij => ?_, fun i => ?_, fun i hi => ?_⟩
    · rename_i i j
      change (a i.val).1 < (a j.val).1
      rw [ha i, ha j]
      exact e.strictMono hij
    · rw [ha i]
      exact Finsupp.mem_support_iff.mp (e i).property
    · exact dite_eq_right (not_lt_of_ge hi)
  refine ⟨⟨(n, a), valid⟩, ?_⟩
  ext x
  by_cases hx : x ∈ f.support
  · let j := e.symm (⟨x, hx⟩ : f.support)
    have he : (e j).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    have hidx : (a j.val).1 = x := (congrArg Prod.fst (ha j)).trans he
    calc
      pack (n,a) x = pack (n,a) (a j.val).1 := congrArg (pack (n,a)) hidx.symm
      _ = (a j.val).2 := pack_eval_visible valid j
      _ = f x := (congrArg Prod.snd (ha j)).trans (congrArg f he)
  · have hn : ¬ ∃ i : Fin n, (a i.val).1 = x := by
      rintro ⟨i, h⟩
      rw [ha i] at h
      exact hx (h ▸ (e i).property)
    exact (pack_eval_not_visible hn).trans (Finsupp.notMem_support_iff.mp hx).symm

def canonicalCode {X : Type u} {C : Type v} [LinearOrder X] [Inhabited X] [AddCommMonoid C] :
    (X →₀ C) ≃ Canonical X C :=
  (Equiv.ofBijective (fun p : Canonical X C => pack p.val)
    ⟨canonical_pack_injective, canonical_pack_surjective⟩).symm

theorem pack_canonicalCode {X : Type u} {C : Type v}
    [LinearOrder X] [Inhabited X] [AddCommMonoid C] (f : X →₀ C) :
    pack (canonicalCode f).val = f :=
  canonicalCode.symm_apply_apply f

end
end InvariantsUniversality.LevelDivision.Code

#print axioms InvariantsUniversality.LevelDivision.Code.canonicalCode

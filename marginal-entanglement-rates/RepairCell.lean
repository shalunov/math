module

public import RepairGrover
public import RepairCosts
public import RepairProgram
public import Mathlib.Logic.Function.Basic

@[expose] public section


/-! One measured Grover address and verified replacement on the addressed register.
The second component of a branch is the discarded site's basis label, a Kraus
index, not an extra measurement of the other sites. Padding is unmarked. -/
open Finset
noncomputable section
namespace Marginal
variable {A H : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H] [Zero H]

def defects (x : A → H) := univ.filter (fun i => x i ≠ 0)

@[simp] lemma mem_defects {x : A → H} {i : A} : i ∈ defects x ↔ x i ≠ 0 := by
  simp [defects]

def read {S : Finset A} (x : A → H) : Option S → H
  | none => 0
  | some i => x i.val

def reset {S : Finset A} (x : A → H) : Option S → A → H
  | none => x
  | some i => Function.update x i.val 0

def weight (S : Finset A) (x : A → H) (a : Option S) : ℝ :=
  iterate (address S (queries S.card)) (fun b => read x b ≠ 0) (queries S.card) a

lemma unit_weight (S : Finset A) (x : A → H) : ∑ a : Option S, weight S x a ^ 2 = 1 := by
  have h : Fintype.card S ≤ (queries S.card)^2 := by simpa using block_size S.card
  simp only [weight,sq]
  exact iterate_unit _ _ (address_unit S _ (by unfold queries;positivity) h) _

def patch (S : Finset A) : Program (A → H) where
  Branch := Option S × H
  move b x := reset x b.1
  amp b x := if b.2 = read x b.1 then weight S x b.1 else 0
  unit x := by
    rw [Fintype.sum_prod_type]
    simp only [ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_ite_eq',mem_univ,ite_true]
    exact unit_weight S x
  inj b x y hx hy he := by
    obtain ⟨a,h⟩ := b
    have hx' : h = read x a := by by_contra hn; simp [hn] at hx
    have hy' : h = read y a := by by_contra hn; simp [hn] at hy
    cases a with
    | none => exact he
    | some i =>
      change Function.update x i.val (0:H) = Function.update y i.val (0:H) at he
      funext j
      by_cases hj : j = i.val
      · subst j; exact hx'.symm.trans hy'
      simpa [hj] using congrFun he j

lemma patch_preserves (S : Finset A) (x : A → H)
    (b : (patch S (H:=H)).Branch) :
    defects ((patch S).move b x) ⊆ defects x := by
  obtain ⟨a,h⟩ := b
  change defects (reset x a) ⊆ defects x
  cases a with
  | none => exact Subset.rfl
  | some u =>
    intro j hj
    by_cases he : j=u.val
    · subst j
      simp [reset] at hj
    · simpa [reset,he] using hj

lemma unique_mark (S : Finset A) (x : A → H) (i : S) (hi : x i.val ≠ 0)
    (h : ∀ j : S, j ≠ i → x j.val = 0) (a : Option S) :
    weight S x a = if a=some i then 1 else 0 := by
  have hm : (fun b : Option S => read x b ≠ 0) = (· = some i) := by
    funext b
    cases b with
    | none => simp [read]
    | some j =>
      by_cases hj : j=i
      · subst j; simp [read,hi]
      · simp [read,h j hj,hj]
  have hsz : Fintype.card S ≤ (queries S.card)^2 := by simpa using block_size S.card
  have hq : 0 < queries S.card := by unfold queries;positivity
  have e := exact_search (address S (queries S.card)) (some i) _ hq
      (address_unit S _ hq hsz) (by rfl) a
  unfold weight
  rw [← e]
  congr 1

/-- A surviving defect in a tested set was accompanied by another defect. -/
lemma patch_survival (S : Finset A) (x : A → H) (b : (patch S (H:=H)).Branch)
    (hb : (patch S).amp b x ≠ 0) (i : A) (hi : i ∈ S)
    (hs : i ∈ defects ((patch S).move b x)) :
    ∃ j ∈ S, i ≠ j ∧ j ∈ defects x := by
  by_contra! h
  have hx := mem_defects.mp (patch_preserves S x b hs)
  let u : S := ⟨i,hi⟩
  have ho : ∀ j : S, j ≠ u → x j.val = 0 := by
    intro j hj
    have hn : i ≠ j.val := fun h' => hj (Subtype.ext h'.symm)
    simpa using h j.val j.property hn
  obtain ⟨a,z⟩ := b
  change (if z = read x a then weight S x a else 0) ≠ 0 at hb
  rw [unique_mark S x u hx ho a] at hb
  by_cases ha : a=some u
  · subst a
    change i ∈ defects (reset x (some u)) at hs
    simp [reset,u] at hs
  · simp [ha] at hb

#print axioms patch_survival
end Marginal
end

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation

/-!
Finite cyclic law and coupling, from Sections 1.2 and 3.3 of the manuscript.
All probabilities below are exact finite laws, expressed by equal-size fibers
or equivalently by cross-multiplied expectations of arbitrary natural-valued
tests. The code uses no semiring division and no native evaluator.
-/

namespace PFJ.Cyclic

abbrev G := Fin 8

/-- Two complementary sets of allowed totals, indexed by two bits. -/
def alphabet : Bool → Fin 4 → G
  | false => ![0, 1, 3, 4]
  | true  => ![2, 5, 6, 7]

/-- Observing the total recovers the coded bit. -/
def secret : G → Bool := ![false, false, true, false, false, true, true, true]

def index : G → Fin 4 := ![0, 1, 0, 2, 3, 1, 2, 3]

theorem secret_alphabet : ∀ i a, secret (alphabet i a) = i := by decide
theorem index_alphabet : ∀ i a, index (alphabet i a) = a := by decide
theorem alphabet_index : ∀ t, alphabet (secret t) (index t) = t := by decide

/-- Each row is a pair of entries. Repeated entries give a singleton law. -/
def table : Bool → G → Bool → G
  | false => fun d b => if b then ![4, 3, 1, 1, 4, 4, 3, 4] d
    else ![0, 0, 1, 0, 0, 3, 3, 1] d
  | true => fun d b => if b then ![6, 6, 5, 7, 6, 5, 7, 7] d
    else ![2, 5, 5, 2, 2, 2, 7, 6] d

/-- For a fixed total, distinguish the four preimages of the lookup. -/
private def slot : Bool → G → Bool → Fin 4
  | false => fun d b => if b then ![0, 0, 1, 2, 1, 2, 3, 3] d
    else ![0, 1, 0, 2, 3, 1, 2, 3] d
  | true => fun d b => if b then ![0, 1, 2, 0, 2, 3, 2, 3] d
    else ![0, 0, 1, 1, 2, 3, 1, 3] d

private def back : Bool → Fin 4 → Fin 4 → G × Bool
  | false => ![![(0, false), (1, false), (3, false), (4, false)],
    ![(2, false), (2, true), (3, true), (7, false)],
    ![(1, true), (5, false), (6, false), (6, true)],
    ![(0, true), (4, true), (5, true), (7, true)]]
  | true => ![![(0, false), (3, false), (4, false), (5, false)],
    ![(1, false), (2, false), (2, true), (5, true)],
    ![(0, true), (1, true), (4, true), (7, false)],
    ![(3, true), (6, false), (6, true), (7, true)]]

theorem table_valid : ∀ i d b, secret (table i d b) = i := by decide

/-- Matching the total for the other copy requires reversing the lookup in some columns. -/
def turn (i : Bool) (d : G) (b : Bool) : Bool :=
  if d = 4 ∨ (i = true ∧ (d = 3 ∨ d = 5)) then !b else b

theorem table_turn : ∀ i d b, table i (-d) (turn i d b) = table i d b + d := by
  decide

theorem turn_twice : ∀ i d b, turn i (-d) (turn i d b) = b := by decide

private theorem back_slot : ∀ i d b, back i (index (table i d b)) (slot i d b) = (d,b) := by
  decide

private theorem slot_back : ∀ i a b, (index (table i (back i a b).1 (back i a b).2),
    slot i (back i a b).1 (back i a b).2) = (a,b) := by
  decide

/-- The first coordinate is uniform in the four permitted totals. -/
def balanced (i : Bool) : G × Bool ≃ Fin 4 × Fin 4 where
  toFun p := (index (table i p.1 p.2), slot i p.1 p.2)
  invFun p := back i p.1 p.2
  left_inv p := back_slot i p.1 p.2
  right_inv p := slot_back i p.1 p.2

theorem balanced_fst (i : Bool) (d : G) (b : Bool) :
    alphabet i (balanced i (d,b)).1 = table i d b := by
  change alphabet i (index (table i d b)) = _
  exact (congrArg (fun j => alphabet j (index (table i d b))) (table_valid i d b).symm).trans
    (alphabet_index _)

section Uniform

variable {Ω Y Z : Type} [Fintype Ω] [Fintype Y] [Fintype Z]

/-- For finite uniform input, all event counts give the uniform law on the output.
The natural-valued tests include every event indicator. -/
def Uniform (f : Ω → Y) : Prop :=
  ∀ g : Y → ℕ, (∑ x, g (f x)) * Fintype.card Y = (∑ y, g y) * Fintype.card Ω

theorem uniform_of_split (f : Ω → Y) (e : Ω ≃ Y × Z) (hf : ∀ x, (e x).1 = f x) :
    Uniform f := by
  intro g
  rw [Fintype.sum_equiv e (fun x => g (f x)) (fun p => g p.1) (fun x => congrArg g (hf x).symm),
    Fintype.sum_prod_type_right, Fintype.card_congr e, Fintype.card_prod]
  simp only [Finset.sum_const, Finset.card_univ]
  ac_rfl

theorem Uniform.comp [Nonempty Y] {f : Ω → Y} {g : Y → Z} (hg : Uniform g)
    (hf : Uniform f) : Uniform (fun x => g (f x)) := by
  intro p
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := Y))
  calc
    _ = (∑ y, p (g y)) * Fintype.card Ω * Fintype.card Z := by
      rw [mul_right_comm, hf (fun y => p (g y))]
    _ = _ := by rw [mul_right_comm, hg p, mul_right_comm]

end Uniform

section Single

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Rest (j : ι) := ({a // a ≠ j} → G)

def total (x : ι → G) : G := ∑ a, x a

def rest (j : ι) (x : ι → G) : Rest j := fun a => x a

/-- Keep all but one share and replace the remaining one by the shifted total. -/
def split (j : ι) (h : G) : (ι → G) ≃ G × Rest j :=
  (Equiv.funSplitAt j G).trans
    { toFun := fun p => (h + (p.1 + total p.2), p.2)
      invFun := fun p => ((p.1 - h) - total p.2, p.2)
      left_inv := by
        intro p
        simp [add_comm h]
      right_inv := by
        intro p
        simp [add_comm h] }

theorem split_total (j : ι) (h : G) (x : ι → G) : (split j h x).1 = h + total x := by
  change h + (x j + ∑ a : {a // a ≠ j}, x a) = h + ∑ a, x a
  rw [Fintype.sum_eq_add_sum_compl j x, Finset.sum_subtype ({j}ᶜ : Finset ι)
    (p := (· ≠ j)) (by simp) x]

theorem split_rest (j : ι) (h : G) (x : ι → G) : (split j h x).2 = rest j x := rfl

def fill (j : ι) (h t : G) (z : Rest j) : ι → G := (split j h).symm (t,z)

theorem fill_total (j : ι) (h t : G) (z : Rest j) : h + total (fill j h t z) = t := by
  rw [← split_total j, fill, Equiv.apply_symm_apply]

theorem fill_rest (j : ι) (h t : G) (z : Rest j) : rest j (fill j h t z) = z := by
  rw [← split_rest j h, fill, Equiv.apply_symm_apply]

theorem fill_unique (j : ι) (h : G) (x : ι → G) :
    fill j h (h + total x) (rest j x) = x := by
  rw [← split_total j, ← split_rest j h, fill, Prod.mk.eta, Equiv.symm_apply_apply]


/-- The legal tuples after fixing a disjoint shared face whose shares sum to h. -/
abbrev Legal (ι : Type) [Fintype ι] (i : Bool) (h : G) :=
  {x : ι → G // secret (h + total x) = i}

/-- Exact recoding. The free positions are unchanged and the last two bits pick the total. -/
def recode (j : ι) (i : Bool) (h : G) : Legal ι i h ≃ Rest j × Fin 4 where
  toFun x := (rest j x.1, index (h + total x.1))
  invFun p := ⟨fill j h (alphabet i p.2) p.1, by rw [fill_total, secret_alphabet]⟩
  left_inv x := by
    apply Subtype.ext
    change fill j h (alphabet i (index (h + total x.1))) (rest j x.1) = x.1
    have hcode := alphabet_index (h + total x.1)
    rw [x.2] at hcode
    rw [hcode, fill_unique]
  right_inv p := by
    change (rest j (fill j h (alphabet i p.2) p.1),
      index (h + total (fill j h (alphabet i p.2) p.1))) = p
    rw [fill_rest, fill_total, index_alphabet]

theorem card_legal (j : ι) (i : Bool) (h : G) :
    Fintype.card (Legal ι i h) = 8 ^ (Fintype.card ι - 1) * 4 := by
  rw [Fintype.card_congr (recode j i h), Fintype.card_prod, Fintype.card_fin]
  have hc : Fintype.card {a : ι // a ≠ j} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl (· = j), Fintype.card_subtype_eq]
  rw [Fintype.card_fun, hc, Fintype.card_fin]

theorem uniform_rest (j : ι) (i : Bool) (h : G) :
    Uniform (fun x : Legal ι i h => rest j x.1) :=
  uniform_of_split _ (recode j i h) (fun _ => rfl)

/-- Every proper subtuple has the full uniform product law, regardless of i and h. -/
theorem uniform_proper (p : ι → Prop) [DecidablePred p] (j : ι) (hj : ¬p j)
    (i : Bool) (h : G) :
    Uniform (fun x : Legal ι i h => fun a : Subtype p => x.1 a) := by
  let q : {a // a ≠ j} → Prop := fun a => p a.1
  let _ : DecidablePred q := fun a => inferInstanceAs (Decidable (p a.1))
  let em : Subtype p ≃ Subtype q :=
    { toFun := fun a => ⟨⟨a.1, fun he => hj (he ▸ a.2)⟩, a.2⟩
      invFun := fun a => ⟨a.1.1, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := (Equiv.piEquivPiSubtypeProd q (fun _ => G)).trans
    (Equiv.prodCongr (Equiv.arrowCongr em.symm (Equiv.refl G)) (Equiv.refl _))
  have hu := uniform_of_split (fun z => (e z).1) e (fun _ => rfl)
  exact hu.comp (uniform_rest j i h)

end Single


section Coupling

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Restricting a full edge to the two exclusive lists after fixing the overlap. -/
abbrev Pair (ι κ : Type) [Fintype ι] [Fintype κ] (i : Bool) (h : G) :=
  {p : (ι → G) × (κ → G) // secret (h + total p.1 + total p.2) = i}

/-- Parameterize a legal pair by the left list, the free right entries and the total. -/
def pairCode (ι : Type) [Fintype ι] (r : κ) (i : Bool) (h : G) :
    Pair ι κ i h ≃ (ι → G) × Rest r × Fin 4 where
  toFun p := (p.1.1, recode r i (h + total p.1.1) ⟨p.1.2, p.2⟩)
  invFun w := ⟨(w.1, ((recode r i (h + total w.1)).symm w.2).1),
    ((recode r i (h + total w.1)).symm w.2).2⟩
  left_inv p := by
    apply Subtype.ext
    change (p.1.1, ((recode r i (h + total p.1.1)).symm
      (recode r i (h + total p.1.1) ⟨p.1.2, p.2⟩)).1) = p.1
    rw [Equiv.symm_apply_apply]
  right_inv p := by
    change (p.1, (recode r i (h + total p.1))
      ((recode r i (h + total p.1)).symm p.2)) = p
    rw [Equiv.apply_symm_apply]

abbrev Aux (l : ι) := Fin 4 × Rest l

/-- Given the first left sum u, the second left tuple and fair coin are
a uniform choice of total for the first pair, times independent surplus bits. -/
def remap (l : ι) (i : Bool) (u : G) : (ι → G) × Bool ≃ Fin 4 × Aux l :=
  let e : (G × Rest l) × Bool ≃ (G × Bool) × Rest l :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  (Equiv.prodCongr (split l (-u)) (Equiv.refl Bool)).trans
    (e.trans ((Equiv.prodCongr (balanced i) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

theorem remap_total (l : ι) (i : Bool) (u : G) (y : ι → G) (b : Bool) :
    alphabet i (remap l i u (y,b)).1 = table i (total y - u) b := by
  change alphabet i (balanced i ((split l (-u) y).1,b)).1 = _
  rw [balanced_fst, split_total, add_comm, sub_eq_add_neg]

/-- The independent left lists, one extra fair bit, and the free right entries. -/
abbrev Seed (ι : Type) (r : κ) :=
  (ι → G) × ((ι → G) × Bool) × Rest r

def delta {r : κ} (w : Seed ι r) : G := total w.2.1.1 - total w.1

/-- A common right list sampled from the selected sum fiber. -/
def right (r : κ) (i : Bool) (h : G) (w : Seed ι r) : κ → G :=
  fill r (h + total w.1) (table i (delta w) w.2.1.2) w.2.2

omit [DecidableEq ι] in
theorem right_total (r : κ) (i : Bool) (h : G) (w : Seed ι r) :
    h + total w.1 + total (right r i h w) = table i (delta w) w.2.1.2 :=
  fill_total r _ _ _

/-- The first pair. Its right side will be used verbatim by the second pair. -/
def first (r : κ) (i : Bool) (h : G) (w : Seed ι r) : Pair ι κ i h :=
  ⟨(w.1, right r i h w), by
    change secret (h + total w.1 + total (right r i h w)) = i
    rw [right_total, table_valid]⟩

/-- Expose the first pair as a projection out of an honest bijection. -/
def firstEquiv (l : ι) (r : κ) (i : Bool) (h : G) :
    Seed ι r ≃ Pair ι κ i h × Aux l :=
  let move : (ι → G) × (Fin 4 × Aux l) × Rest r ≃ ((ι → G) × Rest r × Fin 4) × Aux l :=
    { toFun := fun p => ((p.1, p.2.2, p.2.1.1), p.2.1.2)
      invFun := fun p => (p.1.1, (p.1.2.2, p.2), p.1.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  (Equiv.prodCongrRight (fun x => Equiv.prodCongr (remap l i (total x)) (Equiv.refl _))).trans
    (move.trans (Equiv.prodCongr (pairCode ι r i h).symm (Equiv.refl _)))

theorem firstEquiv_fst (l : ι) (r : κ) (i : Bool) (h : G) (w : Seed ι r) :
    (firstEquiv l r i h w).1 = first r i h w := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change fill r (h + total w.1) (alphabet i
      (remap l i (total w.1) (w.2.1.1,w.2.1.2)).1) w.2.2 = right r i h w
    rw [remap_total]
    rfl


/-- Swap left tuples and adjust the fair coin, preserving the common right tuple. -/
def switch {r : κ} (i : Bool) (w : Seed ι r) : Seed ι r :=
  (w.2.1.1, (w.1, turn i (delta w) w.2.1.2), w.2.2)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem delta_switch {r : κ} (i : Bool) (w : Seed ι r) : delta (switch i w) = -delta w := by
  change total w.1 - total w.2.1.1 = -(total w.2.1.1 - total w.1)
  rw [neg_sub]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem switch_switch {r : κ} (i : Bool) (w : Seed ι r) : switch i (switch i w) = w := by
  change (w.1, (w.2.1.1, turn i (delta (switch i w)) (turn i (delta w) w.2.1.2)), w.2.2) = w
  rw [delta_switch, turn_twice]

def swapSeed (ι : Type) [Fintype ι] (r : κ) (i : Bool) : Seed ι r ≃ Seed ι r where
  toFun := switch i
  invFun := switch i
  left_inv := switch_switch i
  right_inv := switch_switch i

omit [DecidableEq ι] in
theorem right_switch (r : κ) (i : Bool) (h : G) (w : Seed ι r) :
    right r i h (switch i w) = right r i h w := by
  have he : h + total w.2.1.1 + total (right r i h w) =
      table i (delta (switch i w)) (turn i (delta w) w.2.1.2) := by
    rw [delta_switch, table_turn, ← right_total r i h w, delta]
    rw [add_right_comm (h + total w.1), add_assoc h (total w.1),
      add_comm (total w.1), sub_add_cancel]
  have ha := fill_unique r (h + total w.2.1.1) (right r i h w)
  rw [he, right, fill_rest] at ha
  exact ha

def second (r : κ) (i : Bool) (h : G) (w : Seed ι r) : Pair ι κ i h :=
  first r i h (switch i w)

omit [DecidableEq ι] in
theorem second_val (r : κ) (i : Bool) (h : G) (w : Seed ι r) :
    (second r i h w).1 = (w.2.1.1, right r i h w) := by
  change (w.2.1.1, right r i h (switch i w)) = _
  rw [right_switch]

theorem first_uniform (l : ι) (r : κ) (i : Bool) (h : G) :
    Uniform (first (ι := ι) r i h) :=
  uniform_of_split _ (firstEquiv l r i h) (firstEquiv_fst l r i h)

theorem second_uniform (l : ι) (r : κ) (i : Bool) (h : G) :
    Uniform (second (ι := ι) r i h) :=
  uniform_of_split _ ((swapSeed ι r i).trans (firstEquiv l r i h))
    (fun w => firstEquiv_fst l r i h (switch i w))

def copies (r : κ) (w : Seed ι r) : (ι → G) × (ι → G) := (w.1, w.2.1.1)

theorem copies_uniform (ι : Type) [Fintype ι] [DecidableEq ι] (r : κ) :
    Uniform (copies (ι := ι) r) := by
  let e : Seed ι r ≃ ((ι → G) × (ι → G)) × Bool × Rest r :=
    { toFun := fun w => ((w.1, w.2.1.1), w.2.1.2, w.2.2)
      invFun := fun z => (z.1.1, (z.1.2, z.2.1), z.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact uniform_of_split _ e (fun _ => rfl)

/-- Conditional cyclic coupling for all finite nonempty exclusive lists.
The seed is a full uniform product. Its two legal pair projections are
uniform, the right outputs agree pointwise, and the left outputs are
jointly uniform on the unrestricted Cartesian product. -/
theorem independent_copy (l : ι) (r : κ) (i : Bool) (h : G) :
    ∃ f g : Seed ι r → Pair ι κ i h,
      Uniform f ∧ Uniform g ∧
      (∀ w, (f w).1.2 = (g w).1.2) ∧
      Uniform (fun w => ((f w).1.1, (g w).1.1)) := by
  refine ⟨first r i h, second r i h, first_uniform l r i h, second_uniform l r i h,
    ?_, copies_uniform ι r⟩
  intro w
  exact (right_switch r i h w).symm

end Coupling

end PFJ.Cyclic

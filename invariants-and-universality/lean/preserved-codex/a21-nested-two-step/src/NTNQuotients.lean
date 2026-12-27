import NTNTransport

/-! Finite symbolic conclusions. All relations are evaluated on the words,
with the labels proved to present their classes and their actions. -/
noncomputable section
open Function Equiv
namespace ToralAbC.Nested.Sizes
open Symbolic Branch History Window

variable (S : Sizes) (u : Pos) (h : (2*S.K)^2 = S.B) (p₀ p : ℕ) (T : Trees)

def Classes :=
  Injective (S.original u p₀) ∧ Readable (S.original u p₀) ∧
  (∀ a b, S.related u p₀ a b ↔ a.1 = b.1) ∧
  Fintype.card S.OldClass = S.old ∧ Surjective (fun a : S.Letter => a.1) ∧
  (∀ a, {b | S.related u p₀ b a}.ncard = S.old) ∧
  Fintype.card S.Row = (2*S.K)^3 ∧ Surjective S.q ∧
  (∀ child, Injective (S.odometer u h p₀ p child) ∧
    Readable (fun z : S.Row => fun i : S.pos p => fun j : Fin (S.baseLength u p₀) =>
      S.odometer u h p₀ p child z (finProdFinEquiv (i,j))) ∧
    (∀ a b, (∀ i : S.pos p, ∀ j : Fin (S.baseLength u p₀),
       central p₀ (S.initial u).J (S.baseLength u p₀) j.val →
       S.odometer u h p₀ p child a (finProdFinEquiv (i,j)) =
         S.odometer u h p₀ p child b (finProdFinEquiv (i,j))) ↔ a.1 = b.1) ∧
    (Set.range (fun z : S.Row => fun i => (S.common h p child z i).1)).ncard = 2*S.K) ∧
  (∀ a b, (∀ i : S.pos p, central p S.J (S.nextLength p) i.val →
     ∀ j : Fin (S.baseLength u p₀), S.odometer u h p₀ p true a (finProdFinEquiv (i,j)) =
       S.odometer u h p₀ p true b (finProdFinEquiv (i,j))) ↔ S.q a = S.q b) ∧
  (∀ z, {c : S.Second | ∃ w, S.productEqual (S.common h p true z) (S.common h p true w) ∧
        S.q w = c}.ncard = 2*S.K) ∧
  (∀ z, {w : S.Row | ∀ i, central p S.J (S.nextLength p) i.val →
      S.common h p true w i = S.common h p true z i}.ncard = 2*S.K)

def Actions :=
  (∀ a, S.oldMove T 0 a = a) ∧
  (∀ g h a, S.oldMove T (g+h) a = S.oldMove T g (S.oldMove T h a)) ∧
  (∀ g, early T g → ∀ a, S.oldMove T g a = a → g = 0) ∧
  (∀ a, S.move T 0 a = a) ∧
  (∀ g h a, S.move T (g+h) a = S.move T g (S.move T h a)) ∧
  (∀ g, later T 0 g → ∀ a, S.move T g a = a → g = 0) ∧
  (∀ a, S.upper T 0 a = a) ∧
  (∀ g h a, S.upper T (g+h) a = S.upper T g (S.upper T h a)) ∧
  ((second T).length = 2 → ∀ g, later T 1 g → ∀ a, S.upper T g a = a → g = 0) ∧
  (∀ g a, (S.upper T g a).1 = S.move T (rho 0 g) a.1) ∧
  (∀ g, early T g → ∀ z w : S.Row, w.1 = S.move T g z.1 → ∀ i,
    (S.common h p (birthBit T) w i).1 =
      S.oldMove T g (S.common h p (birthBit T) z (toggle (parity g) i)).1)

def Estimates :=
  (∀ z w, z ≠ w →
    S.Thin (S.series h (p^2) 0 z) (S.series h (p^2) 0 w) ∧
    S.Thin (S.series h p 0 z) (S.series h p 0 w)) ∧
  (∀ z w, S.q z ≠ S.q w →
    S.Thin (S.series h (p^2-p) 1 z) (S.series h (p^2-p) 1 w))

variable {p₀ p}

theorem classes (hp₀ : 2 ≤ p₀) (hp : 2 ≤ p) : S.Classes u h p₀ p :=
  ⟨S.original_inj u hp₀,S.original_readable u hp₀,S.original_iff u hp₀,S.old_count,
   S.original_surj,S.old_fiber u hp₀,S.row_count,S.q_surj,
   fun b => ⟨S.odometer_inj u h b hp₀ hp,S.odometer_readable h u hp₀ hp b,
      S.odometer_product u h b hp₀ hp,S.first_count h hp b⟩,
   S.odometer_birth u h hp₀ hp,S.split_count h hp,S.inner_count h hp⟩

theorem actions (hk : Even S.K) (hp : 2 ≤ p) : S.Actions h p T :=
  ⟨S.old_zero T,S.old_add T,fun _ => S.old_free T,S.move_zero T,S.move_add T,
   fun _ => S.move_free T hk,S.upper_zero T,S.upper_add T,
   fun hc _ => S.upper_free T hk hc,S.subordinate T,
   fun _ => S.inherited T h hp (birthBit T)⟩

theorem estimates (hp : 2 ≤ p) : S.Estimates h p := by
  have hpp : 0 < p := by omega
  have hpp' : 0 < p^2-p := Nat.sub_pos_of_lt (by nlinarith)
  exact ⟨fun z w hne =>
    ⟨S.series_thin h (pow_pos hpp 2) 0 z w (Or.inl ⟨rfl,hne⟩),
      S.series_thin h hpp 0 z w (Or.inl ⟨rfl,hne⟩)⟩,
    fun z w hne => S.series_thin h hpp' 1 z w (Or.inr ⟨rfl,hne⟩)⟩

end ToralAbC.Nested.Sizes

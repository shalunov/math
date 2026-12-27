import TernaryDigits1636

/-! All ternary streams, presented by a closed subset of Cantor space.
Every name for a ternary stream has a canonical code. -/
noncomputable section
namespace IU.Model1636.Hosts.Ternary
open Steps IU1631 IU1632 IU1633 RealCount IU1645
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A}

def digit (a b : A) : D A :=
  cutD a (Test.atom 1) (cutD b (Test.atom (1+1)) 0)
def asY (z : RealName A) : Y A := fun n => digit (z (Nat.pair 0 n)) (z (Nat.pair 1 n))
def bits (y : Y A) : RealName A := fun t =>
  (y t.unpair.2).piece (if t.unpair.1 = 0 then 1 else 1+1)

theorem digit_read (x : D A) : digit (x.piece 1) (x.piece (1+1)) = x := by
  refine extD (decideD ⊤ x fun b _ k hk => ?_)
  have no {j : K} (e : k ≠ j) : b ≤ (x.piece j)ᶜ :=
    hk.trans (le_compl_iff_disjoint_right.mpr (x.apart e))
  rcases casesK k with rfl|rfl|rfl
  · exact Test.trans ((no (show (0:K) ≠ 1 by decide)).trans (offD _ _ _))
      (Test.trans ((no (show (0:K) ≠ 1+1 by decide)).trans (offD _ _ _))
        (opp (hk.trans_eq (Test.atom_at _ _).symm)))
  · exact Test.trans (hk.trans (onD _ _ _)) (opp (hk.trans_eq (Test.atom_at _ _).symm))
  exact Test.trans ((no (show (1:K)+1 ≠ 1 by decide)).trans (offD _ _ _))
    (Test.trans (hk.trans (onD _ _ _)) (opp (hk.trans_eq (Test.atom_at _ _).symm)))

@[simp] theorem asY_bits (z : Y A) : asY (bits z) = z := by
  funext n
  simp only [asY,bits,Nat.unpair_pair,ite_true,one_ne_zero,ite_false,digit_read]

theorem cutD_congr {a b : A} {x y z w : D A} (ha : p ⊓ a = p ⊓ b)
    (hx : p ≤ x.agree z) (hy : p ≤ y.agree w) :
    p ≤ (cutD a x y).agree (cutD b z w) := by
  have h := Binary.Chart.Same.of_inf ha
  refine Pad.split a ?_ ?_
  · exact Test.trans (inf_le_right.trans (onD _ _ _)) (Test.trans (inf_le_left.trans hx)
      (opp (((h _ inf_le_left).mp inf_le_right).trans (onD _ _ _))))
  exact Test.trans (inf_le_right.trans (offD _ _ _)) (Test.trans (inf_le_left.trans hy)
    (opp (((h.neg _ inf_le_left).mp inf_le_right).trans (offD _ _ _))))

theorem asY_congr {x y : RealName A} (h : Agree p x y) :
    mask p (asY x) = mask p (asY y) := by
  have e (d : D A) : p ≤ d.agree d := le_top.trans_eq d.agree_self.symm
  exact mask_iff.mpr fun _ => cutD_congr (h _) (e _) (cutD_congr (h _) (e _) (e _))

theorem masked (p : A) (x y : Y A) :
    mask p x = mask p y ↔ Agree p (bits x) (bits y) := by
  constructor
  · intro e t
    have h := mask_iff.mp e t.unpair.2
    exact le_antisymm (le_inf inf_le_left (atD (opp (inf_le_left.trans h)) inf_le_right))
      (le_inf inf_le_left (atD (inf_le_left.trans h) inf_le_right))
  intro h
  simpa only [asY_bits] using asY_congr h

variable {r : V → RealName A} (hr : Bijection r)
def readY (r : V → RealName A) (x : Point A) := asY (realOfColor r x)
def writeY (z : Y A) : Point A := reindex r hr (bits z)

@[simp] theorem write_real (z : Y A) : realOfColor r (writeY hr z) = bits z := by
  funext n
  refine by_cases_index (reindex r hr (bits z)) fun i => ?_
  exact (realOfColor_at r _ i le_rfl n).trans
    ((below.mp (show (reindex r hr (bits z)).piece i ≤ coincide (bits z) (r i) from le_rfl)) n).symm

@[simp] theorem read_write (z : Y A) : readY r (writeY hr z) = z := by
  rw [readY,write_real,asY_bits]

theorem write_eq (p : A) (x y : Y A) :
    p ≤ (writeY hr x).agree (writeY hr y) ↔ mask p x = mask p y := by
  rw [masked,← write_real hr x,← write_real hr y]
  exact ⟨paste_congr r,paste_reflect hr⟩

theorem read_eq (r : V → RealName A) {x y : Point A} (he : p ≤ x.agree y) :
    mask p (readY r x) = mask p (readY r y) := asY_congr (paste_congr r he)

end IU.Model1636.Hosts.Ternary

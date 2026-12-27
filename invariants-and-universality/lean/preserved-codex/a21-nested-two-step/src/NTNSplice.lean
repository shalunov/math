import NTNDecode
import NTNCounts

/-! The birth substitution combines two different rosters. For a birth
the old product relation reads the key, and the central equality test
reads the key and the central label. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Sizes
open Symbolic Window
variable (S : Sizes) {p : ℕ}
abbrev pos (p : ℕ) := Fin (S.J * width p S.L)

def join (a : S.Key) (x y : Fin S.B) (j : Fin S.J) : Pieces p S.L → S.Letter
  | .inl i => S.band (t := p) 0 a y j 0 i
  | .inr (.inl (b,i)) => S.band (t := p^2-p) 1 a x j b i
  | .inr (.inr i) => S.band (t := p) 0 a y j 1 i

def weave (p : ℕ) (a : S.Key) (x y : Fin S.B) (i : S.pos p) :=
  let z := unpack S.J p S.L i
  S.join (p := p) a x y z.1 z.2

theorem weave_at (a : S.Key) (x y : Fin S.B) (j : Fin S.J) (i : Pieces p S.L) :
    S.weave p a x y (place j i) = S.join a x y j i := by
  simp only [weave,unpack_place]

theorem join_flat (p : ℕ) (a : S.Key) (x y : Fin S.B) (j : Fin S.J) :
    Flat (S.join (p := p) a x y j) := by
  refine flat_sum (S.band_flat p 0 a y j 0) (flat_sum ?_ (S.band_flat p 0 a y j 1))
  exact flat_rows (f := fun b => S.band (t := p^2-p) 1 a x j b)
    (fun b => S.band_flat _ _ _ _ _ _)

theorem weave_flat (p : ℕ) (a : S.Key) (x y : Fin S.B) : Flat (S.weave p a x y) :=
  (flat_rows (S.join_flat p a x y)).reindex (unpack S.J p S.L)

theorem join_joint (p : ℕ) (a : S.Key) (x y : Fin S.B) {j l : Fin S.J}
    (hp : (S.stripe j).val % 2 ≠ (S.stripe l).val % 2) :
    Flat fun i : Pieces p S.L => (S.join a x y j i,S.join a x y l i) := by
  refine flat_sum (S.band_pair p 0 a y 0 hp) (flat_sum ?_ (S.band_pair p 0 a y 1 hp))
  exact flat_rows (f := fun b i => (S.band (t := p^2-p) 1 a x j b i,
    S.band (t := p^2-p) 1 a x l b i)) (fun b => S.band_pair _ _ _ _ _ hp)

theorem weave_skew (a : S.Key) (x y x' y' : Fin S.B) (i : S.pos p) :
    (S.weave p (S.flipKey a) x y i).1 = S.flip (S.weave p a x' y' i.rev).1 := by
  obtain ⟨j,q,rfl⟩ := exhaust i
  rw [mirror_place,weave_at,weave_at]
  rcases q with q|⟨b,q⟩|q
  · exact S.band_skew (t := p) 0 a y y' j 0 q
  · exact S.band_skew (t := p^2-p) 1 a x x' j b q
  · exact S.band_skew (t := p) 0 a y y' j 1 q

def productEqual (f g : S.pos p → S.Letter) := ∀ i, (f i).1 = (g i).1

theorem weave_product (hp : 2 ≤ p) (a c : S.Key) (x y z w : Fin S.B) :
    S.productEqual (S.weave p a x y) (S.weave p c z w) ↔ a = c := by
  constructor
  · intro h
    let j : Fin S.J := ⟨0,S.Jpos⟩
    apply S.see_class (t := p) (by omega) (u := 0) (y := y) (z := w) (j := j) (b := 0)
    intro i
    have hh := h (place (p := p) (L := S.L) j (.inl i))
    rw [weave_at,weave_at] at hh
    exact hh
  · rintro rfl i
    obtain ⟨j,q,rfl⟩ := exhaust i
    rw [weave_at,weave_at]
    rcases q with q|⟨b,q⟩|q <;> rfl

theorem weave_birth (hp : 2 ≤ p) (a c : S.Key) (x y z w : Fin S.B) :
    (∀ i, central p S.J (S.J*width p S.L) i.val →
      S.weave p a x y i = S.weave p c z w i) ↔ a = c ∧ x = z := by
  rw [central_iff (by omega : 0 < p) S.Lpos]
  simp_rw [weave_at]
  constructor
  · intro h
    let j : Fin S.J := ⟨0,S.Jpos⟩
    exact (S.see_full (t := p^2-p) (by have : p < p^2 := by nlinarith
                                       omega) (u := 1) (v := 1) (j := j) (l := j)
      (b := 0) (d := 0) (y := x) (z := z) (a := a) (c := c) (h j 0)).2.1
  · rintro ⟨rfl,rfl⟩ j b i
    rfl

theorem weave_exact (hp : 2 ≤ p) (a c : S.Key) (x y z w : Fin S.B) :
    S.weave p a x y = S.weave p c z w ↔ a = c ∧ x = z ∧ y = w := by
  constructor
  · intro h
    obtain ⟨ha,hx⟩ := (S.weave_birth hp a c x y z w).mp (fun i _ => congrFun h i)
    let j : Fin S.J := ⟨0,S.Jpos⟩
    have hh (i : S.time p) : S.band 0 a y j 0 i = S.band 0 c w j 0 i := by
      have he := congrFun h (place (p := p) (L := S.L) j (.inl i))
      rw [weave_at,weave_at] at he;exact he
    exact ⟨ha,hx,(S.see_full (by omega : 0 < p) hh).2.1.2⟩
  · rintro ⟨rfl,rfl,rfl⟩;rfl

end ToralAbC.Nested.Sizes

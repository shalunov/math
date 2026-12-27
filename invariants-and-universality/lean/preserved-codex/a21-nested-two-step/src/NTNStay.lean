import NTNSplice

/-! The case without a new quotient uses two adjacent ordinary substitution
blocks. The two scales have the same total duration as in the birth case. -/
noncomputable section
open Function Equiv
namespace ToralAbC.Nested.Sizes
open Symbolic Window

variable (S : Sizes) {p : ℕ}
abbrev plainWidth (p : ℕ) := 2*(S.L*p^2)
abbrev plainPos (p : ℕ) := Fin (S.J*S.plainWidth p)
theorem equalWidth (p : ℕ) : S.plainWidth p = width p S.L := by
  rw [width_eq];unfold plainWidth;ring

def plainPiece (a : S.Key) (y : Fin S.B) (j : Fin S.J) (i : Fin (S.plainWidth p)) :=
  S.band (t := p^2) 0 a y j i.divNat i.modNat

def stay (p : ℕ) (a : S.Key) (y : Fin S.B) (i : S.plainPos p) :=
  S.plainPiece (p := p) a y i.divNat i.modNat

theorem stay_at (a : S.Key) (y : Fin S.B) (j : Fin S.J) (b : Fin 2) (i : S.time (p^2)) :
    S.stay p a y (finProdFinEquiv (j,finProdFinEquiv (b,i))) = S.band 0 a y j b i := by
  let z := (j,finProdFinEquiv (b,i))
  change S.band 0 a y (finProdFinEquiv.symm (finProdFinEquiv z)).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv z)).2).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv z)).2).2 = _
  simp only [z,Equiv.symm_apply_apply]

theorem stay_flat (p : ℕ) (a : S.Key) (y : Fin S.B) : Flat (S.stay p a y) := by
  have h (j : Fin S.J) : Flat (S.plainPiece (p := p) a y j) :=
    (flat_rows (S.band_flat (p^2) 0 a y j)).reindex finProdFinEquiv.symm
  exact (flat_rows h).reindex finProdFinEquiv.symm

theorem stay_joint (p : ℕ) (a : S.Key) (y : Fin S.B) {j l : Fin S.J}
    (hp : (S.stripe j).val % 2 ≠ (S.stripe l).val % 2) :
    Flat fun i : Fin (S.plainWidth p) => (S.plainPiece a y j i,S.plainPiece a y l i) :=
  (flat_rows (f := fun b i => (S.band (t := p^2) 0 a y j b i,S.band (t := p^2) 0 a y l b i))
    (fun _ => S.band_pair _ _ _ _ _ hp)).reindex finProdFinEquiv.symm

theorem stay_skew (a : S.Key) (y z : Fin S.B) (i : S.plainPos p) :
    (S.stay p (S.flipKey a) y i).1 = S.flip (S.stay p a z i.rev).1 := by
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b,x⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [Feldman.rev_pair,Feldman.rev_pair,stay_at,stay_at]
  exact S.band_skew _ _ _ _ _ _ _

theorem stay_product (hp : 0 < p) (a c : S.Key) (y w : Fin S.B) :
    (∀ i, (S.stay p a y i).1 = (S.stay p c w i).1) ↔ a = c := by
  constructor
  · intro h
    let j : Fin S.J := ⟨0,S.Jpos⟩
    apply S.see_class (t := p^2) (by positivity) (u := 0) (y := y) (z := w) (j := j) (b := 0)
    intro i
    have hh := h (finProdFinEquiv (j,finProdFinEquiv ((0 : Fin 2),i)))
    rw [stay_at,stay_at] at hh
    exact hh
  · rintro rfl i;rfl

theorem stay_exact (hp : 0 < p) (a c : S.Key) (y w : Fin S.B) :
    S.stay p a y = S.stay p c w ↔ a = c ∧ y = w := by
  constructor
  · intro h
    let j : Fin S.J := ⟨0,S.Jpos⟩
    have hh (i : S.time (p^2)) : S.band 0 a y j 0 i = S.band 0 c w j 0 i := by
      have he := congrFun h (finProdFinEquiv (j,finProdFinEquiv ((0 : Fin 2),i)))
      rw [stay_at,stay_at] at he
      exact he
    exact (S.see_full (by positivity : 0 < p^2) hh).2.1
  · rintro ⟨rfl,rfl⟩;rfl

end ToralAbC.Nested.Sizes

import NTNParameters
import NTNControl

/-! Two prescribed entries on the genuine Words carrier. The old-letter
coding at step one is the inverse of the stage-zero row enumeration. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Plan
open Symbolic History Window

variable (P : Plan)
def start : Angle := ⟨0,1,by decide,by decide⟩
def base : Pos := ⟨2^12,by decide⟩
def oldCode : P.oldType ≃ Fin P.oldRows := Fintype.equivOfCardEq (by rw [P.oldCard,Fintype.card_fin])
def newCode : P.newType ≃ Fin P.newRows := Fintype.equivOfCardEq (by rw [P.newCard,Fintype.card_fin])

abbrev first := P.firstShape start
abbrev firstLength := P.first.J * width P.p₀ P.first.L
abbrev firstCols := P.first.C P.p₀

def origin (z : P.oldType) := (P.shape 0 start).original P.U₀ P.p₀ z
theorem origin_inj : Injective P.origin := (P.shape 0 start).original_inj P.U₀ P.hp₀

def entry₀ : Words Bits 0 start base where
  c := ⟨P.firstCols,Nat.mul_pos P.U₀.property (width_pos (lt_of_lt_of_le (by decide) P.hp₀)
    P.first.Lpos)⟩
  mult := P.first.square_columns P.p₀
  ratio := P.d₀
  even := P.d₀_eq.symm ▸ P.old_even
  lower := 4*P.R₂^2+2
  divisor := ⟨1,by decide⟩
  letters _ z :=
    P.origin (P.oldCode.symm (finCongr P.d₀_eq z.2))
      (z.1.cast (mul_assoc P.first.D P.first.U (width P.p₀ P.first.L)).symm)
  uniform _ := by
    intro j x
    let q := (P.shape 0 start).original_flat P.U₀ P.p₀
      (P.oldCode.symm (finCongr P.d₀_eq j))
    have hh := (q.reindex
      (finCongr (mul_assoc P.first.D P.first.U (width P.p₀ P.first.L)).symm)) x
    rw [Fintype.card_fin,Fintype.card_fin] at hh
    exact Nat.eq_div_of_mul_eq_left base.property.ne' hh

def firstRow (x : P.oldType) := (finCongr P.d₀_eq).symm (P.oldCode x)
theorem reads₀ (w : Word Bits 1) (x : P.oldType) (i : Fin P.firstLength) :
    P.entry₀.letters w (i.cast (mul_assoc P.first.D P.first.U (width P.p₀ P.first.L)),
      P.firstRow x) = P.origin x i := by
  change P.origin (P.oldCode.symm (finCongr P.d₀_eq (P.firstRow x))) i = _
  rw [firstRow,Equiv.apply_symm_apply,Equiv.symm_apply_apply]

variable (a : Angle) (s : Pos)
abbrev S := P.shape 1 a
abbrev cols := (P.S a).C P.p₁
def oldEquiv (hs : s.val = P.oldRows) : P.oldType ≃ Fin s.val :=
  P.oldCode.trans (finCongr hs.symm)
theorem step_eq (hs : s.val = P.oldRows) : s.val * P.d₁.val = P.newRows := by
  rw [hs,P.d₁_eq]
def nextEquiv (hs : s.val = P.oldRows) : Fin (s.val*P.d₁.val) ≃ P.newType :=
  (finCongr (P.step_eq s hs)).trans P.newCode.symm

def source (child : Bool) (z : P.newType) :=
  (P.S a).array (P.shape_ok 1 a) P.p₁ child z

def entry₁ (hs : s.val = P.oldRows) (past : List (Pos × Pos × Pos)) : Words Bits 1 a s where
  c := ⟨P.cols a,Nat.mul_pos P.U₁.property (width_pos (lt_of_lt_of_le (by decide) P.hp₁)
    (P.S a).Lpos)⟩
  mult := by
    change s.val^2 ∣ P.cols a
    rw [hs,oldRows,sq P.A]
    exact (P.S a).square_columns P.p₁
  ratio := P.d₁
  even := by rw [P.step_eq s hs];exact P.new_even
  lower := max (4*P.R₃^2) (9*(Rows.prevEll past)^2)+2
  divisor := ⟨1,by decide⟩
  letters w z := P.oldEquiv s hs (P.source a (w 1) (P.nextEquiv s hs z.2) z.1)
  uniform w := by
    intro j x
    have hh := (((P.S a).flat_array (P.shape_ok 1 a) P.p₁ (w 1) (P.nextEquiv s hs j)).rename
      (P.oldEquiv s hs)) x
    rw [Fintype.card_fin,Fintype.card_fin] at hh
    exact Nat.eq_div_of_mul_eq_left s.property.ne' hh

theorem reads₁ (hs : s.val = P.oldRows) (past : List (Pos × Pos × Pos))
    (T : Trees) (z : P.newType) (i : Fin ((P.S a).D * P.cols a)) :
    (P.entry₁ a s hs past).letters (cut (bits (control T)) 2) (i,(P.nextEquiv s hs).symm z) =
      P.oldEquiv s hs (P.source a (birthBit T) z i) := by
  change P.oldEquiv s hs (P.source a (bits (control T) 1)
    (P.nextEquiv s hs ((P.nextEquiv s hs).symm z)) i) = _
  rw [control_reads,Equiv.apply_symm_apply]

theorem exact_cyclic (hs : s.val = P.oldRows) (past : List (Pos × Pos × Pos))
    (w : Word Bits 2) (j : Fin (s.val*P.d₁.val)) (d : Fin (Twist.blocks 1 a.q))
    (x y : Fin s.val) :
    let W := P.entry₁ a s hs past
    Fintype.card {c : Fin W.c.val //
      (W.letters w (finProdFinEquiv (d,c),j),
       W.letters w (finProdFinEquiv (finRotate _ d,c),j)) = (x,y)} = W.c.val / s.val^2 := by
  have hh := (((P.S a).cyclic_pair (P.shape_ok 1 a) P.p₁ (w 1) (P.nextEquiv s hs j) d).rename
    (prodCongr (P.oldEquiv s hs) (P.oldEquiv s hs))) (x,y)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← sq] at hh
  exact Nat.eq_div_of_mul_eq_left (pow_pos s.property 2).ne' hh

end ToralAbC.Nested.Plan

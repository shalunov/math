import NTNSeries
import NTNMultiplicity

/-! Exact branch semantics of the extra control bit, and the substitution
read back from the very same geometric input at both transitions. -/
noncomputable section
open Function Equiv
namespace ToralAbC.Nested
open Symbolic Branch History Window

namespace History

theorem init_head (b : ℕ → ℕ) (n : ℕ) :
    initial b (n+1) = b 0 :: initial (fun i => b (i+1)) n := by
  rw [initial,List.ofFn_succ];rfl

def replace (b : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => k
  | n+1 => b (n+1)

theorem replace_head (b : ℕ → ℕ) (k n : ℕ) :
    initial (replace b k) (n+1) = k :: initial (fun i => b (i+1)) n :=
  init_head _ _

theorem branch_control (T : Trees) : HasBranch (control T) ↔ HasBranch T := by
  constructor
  · rintro ⟨b,hb⟩
    have h : b 0 ≠ 0 := by
      intro h
      have hh := hb 2
      rw [init_head,init_head,h] at hh
      change false = true at hh
      contradiction
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    refine ⟨replace b k,?_⟩
    rintro (_|n)
    · obtain ⟨u,_,hu⟩ := T.property.2 0
      exact T.property.1 [] u hu
    · have hh := hb (n+1)
      rw [init_head,hk] at hh
      rw [replace_head];exact hh
  · rintro ⟨b,hb⟩
    refine ⟨replace b (b 0+1),?_⟩
    rintro (_|n)
    · rfl
    · rw [replace_head]
      have hh := hb (n+1)
      rw [init_head] at hh
      exact hh
end History

namespace Sizes
variable (S : Sizes) (T : Trees)

theorem old_free {g : Branch.Vector} (hg : early T g) (a : S.OldClass)
    (he : S.oldMove T g a = a) : g = 0 := by
  have hh := toggle_free (by decide : Even 2) (g (first T)) a.1 (congrArg Prod.fst he)
  rw [early_form T hg,hh,Finsupp.single_zero]

theorem old_zero (a : S.OldClass) : S.oldMove T 0 a = a :=
  Prod.ext (toggle_zero a.1) rfl

theorem old_add (g h : Branch.Vector) (a : S.OldClass) :
    S.oldMove T (g+h) a = S.oldMove T g (S.oldMove T h a) :=
  Prod.ext (toggle_add (g (first T)) (h (first T)) a.1) rfl

end Sizes

namespace Plan
variable (P : Plan)

theorem cyclic₀ (w : Word Bits 1) (j : Fin (base.val*P.d₀.val))
    (d : Fin (Twist.blocks 0 start.q)) (x y : Fin base.val) :
    let W := P.entry₀
    Fintype.card {c : Fin W.c.val //
      (W.letters w (finProdFinEquiv (d,c),j),
       W.letters w (finProdFinEquiv (finRotate _ d,c),j)) = (x,y)} = W.c.val / base.val^2 := by
  let S := P.shape 0 start
  let z := S.expand P.U₀ (P.oldCode.symm (finCongr P.d₀_eq j))
  let e := S.alphabet P.U₀
  have hh := ((P.first.cyclic_pair (S.initial_size P.U₀) P.p₀ true z d).rename
    (prodCongr e e)) (x,y)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← sq] at hh
  exact Nat.eq_div_of_mul_eq_left (pow_pos base.property 2).ne' hh

variable (a : Angle) (s : Pos) (hs : s.val = P.oldRows) (past : List (Pos × Pos × Pos))

def decoded (T : Trees) (z : P.newType) (i : (P.S a).pos P.p₁) :=
  (P.oldEquiv s hs).symm ((P.entry₁ a s hs past).letters (cut (bits (control T)) 2)
    (i.cast (mul_assoc (P.S a).D (P.S a).U (width P.p₁ (P.S a).L)), (P.nextEquiv s hs).symm z))

theorem decode_step (T : Trees) (z : P.newType) (i : (P.S a).pos P.p₁) :
    P.decoded a s hs past T z i =
      (P.S a).common (P.shape_ok 1 a) P.p₁ (birthBit T) z i := by
  let k := i.cast (mul_assoc (P.S a).D (P.S a).U (width P.p₁ (P.S a).L))
  refine (congrArg (P.oldEquiv s hs).symm (P.reads₁ a s hs past T z k)).trans ?_
  exact (P.oldEquiv s hs).symm_apply_apply (P.source a (birthBit T) z k)

theorem read_word (T : Trees) (z : P.newType) (i : (P.S a).pos P.p₁)
    (j : Fin P.firstLength) :
    P.entry₀.letters (cut (bits (control T)) 1)
      (j.cast (mul_assoc P.first.D P.first.U (width P.p₀ P.first.L)),
       P.firstRow (P.decoded a s hs past T z i)) =
      (P.S a).odometer P.U₀ (P.shape_ok 1 a) P.p₀ P.p₁ (birthBit T) z
        (finProdFinEquiv (i,j)) := by
  rw [reads₀,decode_step]
  exact ((P.S a).odometer_at P.U₀ (P.shape_ok 1 a) P.p₀ P.p₁ (birthBit T) z i j).symm

end Plan
end ToralAbC.Nested

import RR.ModelCubeWeights
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

theorem change (c : Coins m) (u : Measured F) (v : Measured H)
    (d : Inside a) (w : ∀ i, i < m → a i < m)
    (t : ∀ i, i < m → a (a i) = i)
    (e : ∀ i, i < m → F (point c i) = H (point c (a i))) :
    mass c F = mass c H := by
  apply anti (mass_reindex c u v d w t e) (mass_reindex c v u d w t _)
  intro i h
  rw [e _ (w _ h),t _ h]

def Transform (T : Real M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {Y : Γ → Real M}, RV A Y → RV A (fun z => T (Y z))

theorem reflect (c : Coins m) {T : Real M → Real M}
    (u : Measured F) (v : Window c.width F)
    (t : Transform T) (j : ∀ x, T (T x) = x)
    (a : ∀ x y, Agree x y c.width → Agree (T x) (T y) c.width) :
    mass c (fun x => F (T x)) = mass c F := by
  let f := fun i => Grid.digit c (T (point c i))
  have e : Inside f := graph_exists (Grid.digitD c (t (pointD c (Num.norm (V.root M)))))
  apply change c (F:=fun x => F (T x)) (fun x => u (t x)) u e (fun _ _ => (Grid.digit_get c _).1)
  · intro i h
    apply (Grid.draw_design h _).mpr
    have z := a _ _ (point_eq c (T (point c i)))
    rw [j] at z
    exact fun _ l => (z _ l).symm
  intro i _
  exact (v _ _ (point_eq c _)).symm

def other (i : N M) : N M := if i = 0 then 1 else 0

theorem otherD {I : Γ → N M} (v : Num A I) :
    Num A (fun z => other (I z)) :=
  Num.cond (v.eq (Num.const 0)) (Num.const _) (Num.const _)

theorem unit_ne : (1 : N M) ≠ 0 := fun t => ne_of_lt (next (0 : N M)) t.symm

theorem alternatives (x : Real M) (i : N M) : bit x i = 0 ∨ bit x i = 1 := by
  unfold bit
  split <;> simp

def flip (i : N M) (x : Real M) :=
  tape (fun k => if k = i then other (bit x k) else bit x k)

theorem flipD (i : N M) : Transform (flip i) := by
  intro Γ A Y y
  let a := Num.norm (V.last A)
  exact FnV.tape (Num.cond (a.eq (Num.const _)) (otherD (bitD y.up a)) (bitD y.up a))

theorem flip_bit (i : N M) (x : Real M) (k : N M) :
    bit (flip i x) k = if k = i then other (bit x k) else bit x k := by
  let a := Num.norm (V.root M)
  have h : Inside (fun k => if k = i then other (bit x k) else bit x k) :=
    graph_exists (Num.cond (a.eq (Num.const _)) (otherD (bitD (RV.const _) a))
      (bitD (RV.const _) a))
  rw [flip,h.bit_tape]
  split
  · simp only [other,IU823FO.bool]
    split <;> simp [unit_ne]
  exact bit_bool _ _

theorem flip_flip (i : N M) (x : Real M) : flip i (flip i x) = x := by
  apply Real.by_bit
  intro k
  rw [flip_bit,flip_bit]
  split
  · rcases alternatives x k with h|h <;> simp [h,other,unit_ne]
  rfl

theorem flip_mass (c : Coins m) (u : Measured F) (v : Window c.width F) (i : N M) :
    mass c (fun x => F (flip i x)) = mass c F := by
  apply reflect c u v (flipD i) (flip_flip i)
  intro x y h k l
  rw [flip_bit,flip_bit,h _ l]

end Energy

end Shift
end Lottery
end Listing
end RR.Internal

import RelativeBorel1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}

/-- A set-coded host of tuples. R0 and R1 are the two binary tests, and S
is the ternary test on the first coded pair and the last coordinate. -/
abbrev R0 (V : ZFCModel.{0}) (H : V.obj) := π₀ V H
abbrev R1 (V : ZFCModel.{0}) (H : V.obj) := arg V H
abbrev S3 (V : ZFCModel.{0}) (H x y d : V.obj) := V.atPair (res V H) (V.ordered x y) d

def Horn (V : ZFCModel.{0}) (H : V.obj) :=
  ∀ x y z d, V.atPair (R0 V H) x y → V.atPair (R1 V H) y z → V.atPair (R1 V H) y d → ¬ S3 V H x z d

def Reflects (V : ZFCModel.{0}) (R A γ : V.obj) :=
  ∀ x i, V.mem x γ → V.mem i γ →
    (∃ k, V.mem k V.omegaTwo ∧ V.mem i k ∧ V.atPair R x (V.ev A k)) →
      ∃ j, V.mem j γ ∧ V.mem i j ∧ V.atPair R x (V.ev A j)

def Good (V : ZFCModel.{0}) (H A γ : V.obj) :=
  (∀ i, V.mem i γ → V.mem (V.ev A i) γ) ∧ Reflects V (R0 V H) A γ ∧ Reflects V (R1 V H) A γ

def Picker (V : ZFCModel.{0}) (R A U J : V.obj) :=
  V.Map J U V.omegaTwo ∧ ∀ x i k, V.mem x V.omegaTwo → V.mem i V.omegaTwo →
    V.mem k V.omegaTwo → V.mem i k → V.atPair R x (V.ev A k) →
      V.mem i (V.ev J (V.ordered x i)) ∧ V.atPair R x (V.ev A (V.ev J (V.ordered x i)))

theorem picker (b : V.Product V.omegaTwo V.omegaTwo U) (R A : V.obj) :
    ∃ J, Picker V R A U J := by
  obtain ⟨J,m,e⟩ := totalize
    (R:=fun t j => V.mem (π₁ V t) j ∧ V.atPair R (π₀ V t) (V.ev A j))
    (by cells1634) U V.omegaTwo (zero_two V)
  refine ⟨J,m,?_⟩
  intro x i k hx hi hk ik r
  have u := pair_of b hx hi
  have a := e _ u ⟨k,hk,by rw [π₀_pair,π₁_pair];exact ⟨ik,r⟩⟩
  rw [π₀_pair,π₁_pair] at a
  rw [ev_map m u]
  exact a

def Bounds (V : ZFCModel.{0}) (F I : V.obj) :=
  ∀ a, V.mem a V.omegaTwo → ∀ x i, Within V a x → Within V a i →
    V.mem (V.ev I (V.ordered x i)) (V.ev F a)

def ClosedAtPoint (V : ZFCModel.{0}) (F γ : V.obj) :=
  ∀ a, V.mem a γ → V.mem (V.ev F a) γ

theorem Bounds.closed (b : Bounds V F I) (g : V.mem z V.omegaTwo)
    (h : ClosedAtPoint V F z) (x i : V.obj) (hx : V.mem x z) (hi : V.mem i z) :
    V.mem (V.ev I (V.ordered x i)) z := by
  have o := (inf_two V).1.1
  have w (a) (ha : V.mem a z) (u : Within V a x) (v : Within V a i) :=
    o.2.1 _ g _ (h _ ha) _ (b _ (o.1 _ g _ ha) _ _ u v)
  rcases Face.larger (ord_mem o g) hx hi with u|u
  · exact w _ hx ((V.mem_succ _ _).mpr (.inr rfl)) u
  exact w _ hi u ((V.mem_succ _ _).mpr (.inr rfl))

theorem Picker.reflect (v : Picker V R A U I) (b : Bounds V F I)
    (g : V.mem z V.omegaTwo) (h : ClosedAtPoint V F z) : Reflects V R A z := by
  rintro x i hx hi ⟨k,hk,ik,r⟩
  have s := (inf_two V).1.1.1 _ g
  exact ⟨_,b.closed g h _ _ hx hi,v.2 _ _ _ (s _ hx) (s _ hi) hk ik r⟩

end Interval
end IU1636.Relative

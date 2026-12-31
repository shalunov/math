import MartinLR.Transfer.Alternative

/-! Prefix equality for triangular arrays and uniqueness of both
the recovered input and the hypothetical output at a random input. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

variable {R O Y Z B : Real M}

def Same (h : N M) (Y Z : Real M) := ∀ i, i<h → lane i Y=lane i Z

theorem packed (n : N M) (u : Same h Y Z) : pack n Y h=pack n Z h := by
  apply D.ind (r:=fun i => i≤h → pack n Y i=pack n Z i) _ _ _ h (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (((FnV.fixed (pack_in _ _)).call i).eq
      ((FnV.fixed (pack_in _ _)).call i))
  · intro _
    rw [start,start]
  intro i e a
  rw [add_row,add_row,e (le_of_lt (Sle.mp a)),u i (Sle.mp a)]

theorem outputs (t : Regular h n f) (a : RandomRows h O R) (b : Same h R B)
    (u : Exact h n f R Y) (v : Exact h n f B Z) : Same h Y Z := by
  let P := fun i => i<h → lane i Y=lane i Z
  have d : LocalPred M P := by
    intro Γ A I i
    let j := Num.norm (V.last A)
    have w := D.allN (r:=fun z j => IU823FO.bit (lane (I z) Y) j=IU823FO.bit (lane (I z) Z) j)
      ((IU821FO.bitD (laneD i.up (RV.const Y)) j).eq (IU821FO.bitD (laneD i.up (RV.const Z)) j))
    exact (i.lt (Num.const _)).imp (w.congr fun _ => ⟨Real.by_bit,fun p _ => by rw [p]⟩)
  intro i l
  by_cases x : ∃ j, ¬P j
  · have w : LocalPred M (fun j => ¬P j) := fun j => (d j).neg
    obtain ⟨j,q,s⟩ := Machine.least (P:=fun j => ¬P j) (w (Num.norm (V.root M))) x
    refine (q ?_).elim
    intro r
    have p : Same j Y Z :=
      fun i e => not_not.mp (s _ e) (IU823FO.trans e r)
    have z := (graph_iff t).mp v j r
    rw [←law_eq t r (packed n p),←b j r] at z
    exact unique_output _ (a _ r) ((graph_iff t).mp u j r) z
  exact not_not.mp (fun z => x ⟨i,z⟩) l

theorem inputs (t : Regular h n f) (a : RandomRows h O R) (p : Same h Y Z)
    (u : Exact h n f R Y) (v : Exact h n f B Z) : Same h R B := by
  intro i l
  have z := (graph_iff t).mp v i l
  have b : Same i Y Z := fun j w => p j (IU823FO.trans w l)
  rw [←law_eq t l (packed n b),←p i l] at z
  exact unique_input _ (a _ l) ((graph_iff t).mp u i l) z

end Mesh
end Kernel
end CDF
end MartinLR.Transfer

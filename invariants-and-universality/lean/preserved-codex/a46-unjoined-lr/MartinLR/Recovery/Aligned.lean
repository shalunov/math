import MartinLR.Recovery.Telescope
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open FirstJump Signed Triangle
open FirstJump.Coding.Internal (Clock vd Later)
variable {E : Real M} {C β : Real M → Real M} {f h : Real M} {l e : N M}

/-- Signal n uses row chartRow i (S n). Select the price at exactly
that row while keeping all the existential data at n. -/
theorem aligned (a : Obstruction E β C i U l j e w x f z h r s) (p : N M) :
    ∃ d, Later fun n =>
      Charges (data C i) s r z d (S n) p ∧
      ∃ k m L, Correct z k (Triangle.table m L) ∧ High f e (lo (lo i)) n w (hi i) k m L ∧
        TruePrice E β C (strong (data C i)) x z h i n w k m L ∧
        Nearby E β C i U l j w x r s n k m L := by
  obtain ⟨d,u,t⟩ := a.2.2.2 p
  exact ⟨d,u,fun n b => ⟨(t _ (ll b (le_of_lt (next n)))).1,(t n b).2⟩⟩
end MartinLR.Recovery.Hidden

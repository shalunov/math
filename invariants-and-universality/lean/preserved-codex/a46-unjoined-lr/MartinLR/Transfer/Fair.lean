import MartinLR.Transfer.Compare

/-! Finite comparison bound under either actual sign, with the same
input in both conditional integral graphs. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 220000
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

open Charge
variable {E Q : N M → Prop} {b₀ d : N M}

def up (E : N M → Prop) (n d : N M) :=
  Charge.weight E (n*d+tally (no E) n) (IU823FO.cut (n*d) (tally E n))
def down (E : N M → Prop) (n d : N M) :=
  Charge.weight E (IU823FO.cut (n*d) (tally (no E) n)) (n*d+tally E n)

theorem fair (b : 0<b₀) (e : LocalPred M E) (q : LocalPred M Q)
    (t : volume b₀ h=n) (p : 2≤d) (lo : n≤4*tally E n) (hi : 2*tally E n≤n) :
    let compare := fun i j r =>
      Fits h b₀ (up E n d) i j ∧ Fits h b₀ (down E n d) i r ∧ E j ∧ ¬E r
    ((∀ i j r, i<n → j<n → r<n → compare i j r → Q j) ∨
     (∀ i j r, i<n → j<n → r<n → compare i j r → Q r)) → n≤4*d*tally Q n := by
  let a := tally E n
  let z := tally (no E) n
  have s : a+z=n := Charge.split e _
  have m : 0<n := t ▸ vol_pos b h
  have w : n≤n*d := ll (.inl (times_one n).symm)
    (mul_lle n (ll (le_of_lt (next _)) p))
  have plus' : Tilt.Heights a z n d (n*d+z) (IU823FO.cut (n*d) a) :=
    by unfold Tilt.Heights; simp only [←Counting.mul_eq,Limit.mul_bridge]; exact .inl ⟨trivial,(comm _ _).trans (restore (ll (leP a z) (ll (.inl s) w)))⟩
  have neg : Tilt.Heights a z n d (IU823FO.cut (n*d) z) (n*d+a) :=
    by unfold Tilt.Heights; simp only [←Counting.mul_eq,Limit.mul_bridge]; exact .inr ⟨(comm _ _).trans (restore (ll (leQ a z) (ll (.inl s) w))),trivial⟩
  have sp := Counting.quarter a z n s
  simp only [←Counting.mul_eq,Limit.mul_bridge] at sp
  have span := sp lo hi
  have u := (Tilt.bounded s p plus').2.2.1
  have v := (Tilt.bounded s p neg).2.2.2
  simp only [←Counting.mul_eq,Limit.mul_bridge] at u v
  change 3*n*n≤16*a*z at span
  obtain ⟨H,k,o,x,i,j,g⟩ := tickets b e p t plus'
  obtain ⟨G,l,o',x',i',j',g'⟩ := tickets b e p t neg
  intro _
  rintro (c|c)
  · exact compare o o' (weightD e _ _) (weightD e _ _) e q m x x' i i' j j'
      (fun _ t => ite_eq_left t) (fun _ t => ite_eq_right t) span u
      (fun i j r a b d y z u v => c i j r a b d ⟨g _ _ a b y,g' _ _ a d z,u,v⟩)
  have y : no (no E)=E := funext fun i => propext (not_not (a:=E i))
  apply compare o' o (weightD e _ _) (weightD e _ _) (noD e) q m x' x i' i j' j
  · intro i h
    rw [y]
    exact ite_eq_right h
  · intro i h
    exact ite_eq_left (not_not.mp h)
  · rw [y]
    rw [show 16*tally (no E) n*tally E n=16*a*z by unfold a z;grind]
    exact span
  · rw [y]
    exact v
  intro i r j a b d u v w l
  exact c i j r a d b ⟨g _ _ a d v,g' _ _ a b u,not_not.mp l,w⟩

end Kernel
end CDF
end MartinLR.Transfer


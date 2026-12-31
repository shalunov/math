import Directed.RootFlip
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace PrefixGap
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
open Energy
variable {F G H₀ L U₀ V₀ : Real M → N M} {C₀ : Coins m} {φ ψ : Real M → Real M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {c : Coins m}
open Weight
open Wave
variable {A₁ A₂ B₁ B₂ : Weight c} {U₁ V₁ W₁ : Wave c}
open Product.Letter
variable {T₁ T₂ : Mirror M} {r r₁ r₂ : N M}

def expense (A : Weight c) (i : N M) (g : List (Mirror M)) : N M :=
  g.foldr (fun T r => diff (A.proj i) ((pullW T A).proj i)+r) 0

def cuts (A : Weight c) (i : N M) (g : List (Mirror M)) : N M :=
  g.foldr (fun T r => charge T A i+r) 0

def taxes (A : Weight c) (g : List (Mirror M)) : N M :=
  g.foldr (fun T r => diff A (pullW T A)+r) 0

theorem initial (A : Weight c) (g : List (Mirror M)) :
    expense A 0 g = m*m*taxes A g := by
  induction g with
  | nil => simp only [expense,taxes,List.foldr_nil]; grind only
  | cons T g q => simp only [expense,taxes,List.foldr_cons,diff_start] at q ⊢;grind only

theorem costD {A₀ : Ctx M Γ} (A : Weight c) (t : Num A₀ p) (g : List (Mirror M)) :
    Num A₀ (fun x => expense A (p x) g) := by
  induction g with
  | nil => exact Num.const 0
  | cons T g h => exact (normScalar c (backD c A.read) (backD c (pullW T A).read) t).add h

theorem cost_drop (A : Weight c) (g : List (Mirror M)) (i : N M) :
    cuts A i g + expense A (S i) g = expense A i g := by
  induction g with
  | nil => exact p0 _
  | cons T g h =>
    simp only [expense,cuts,charge,List.foldr_cons] at h ⊢
    have := loss_drop A (pullW T A) i
    grind only

theorem cuts_mem (A : Weight c) (g : List (Mirror M)) (i : N M) (h : T₁ ∈ g) :
    charge T₁ A i ≤ cuts A i g := by
  induction g with
  | nil => simp at h
  | cons T g t =>
    change charge T₁ A i ≤ charge T A i + cuts A i g
    rcases List.mem_cons.mp h with rfl|u
    · exact leP _ _
    exact ll (t u) (ll (leP _ _) (.inl (comm _ _)))

def system (M : Model.{u}) : List (Mirror M) :=
  [firstFlip 0, firstFlip 1,prev1 0,prev1 1,prev1 2,prev2 0,prev2 1,prev2 2]

theorem residues (i : N M) : residue i = 0 ∨ residue i = 1 ∨ residue i = 2 := by
  have h : residue i < S (S (S 0)) := (split_spec (three_pos _) i).1
  rcases ltS.mp h with e|l
  · exact .inr (.inr e)
  rcases ltS.mp l with e|w
  · exact .inr (.inl e)
  exact .inl (anti (ltS.mp w) (zle _))

theorem first_mem (i : N M) : prev1 (residue i) ∈ system M := by
  rcases residues i with h|h|h <;> simp [h,system]

theorem second_mem (i : N M) : prev2 (residue i) ∈ system M := by
  rcases residues i with h|h|h <;> simp [h,system]

end PrefixGap

end Directed

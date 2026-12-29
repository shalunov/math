import RR.ModelWalkSignal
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

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩
local instance : Std.Associative (@times M) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (@times M) := ⟨times_comm⟩
variable {U W₁ : Real M → N M}

open Reading Path
variable {B V₀ a₀ : Real M} {b d h C w l : N M} {I K : Γ → N M} {X Z : Γ → Real M}

open Trial
variable {α β γ δ ε ι : Fn M} {p q R : Op M} {g : Real M → Real M}

variable {J : Bi M} {G : Real M → Prop} {t v : N M}

theorem low_error (ad : AD M) (u : BiD J) (z : ev (ninth M) ≤ d)
    (sol : Solves c p q R) (a : Calibrates r (eight (pow d)) R g J G)
    (l : S k ≤ s) (v₀ : ¬High J i (sample v) (lo v)) :
    Thin (fun x => G x ∧ signal r d c R v i s (visible g x)) k := by
  let n := widthOf v i s
  have e : S k ≤ n := ll l (leQ _ _)
  obtain ⟨B,h,f⟩ := low_cap ad u v₀ s
  have t := pos_tape sol z (later d n) h f r g
  apply ((cheaper (time_loss a n) e).either (cheaper t (ll e (leP _ _)))).sub
  rintro x ⟨b,p⟩
  by_cases y : accurateAt r (eight (pow d)) R g J (tapeTime d n) n x
  · exact .inr ⟨y,fun h => nlt h p⟩
  exact .inl ⟨b,y⟩

theorem high_error (z : ev (ninth M) ≤ d)
    (sol : Solves c p q R) (a : Calibrates r (eight (pow d)) R g J G)
    (v₀ : High J i (sample v) (lo v)) :
    ∃ j, ∀ s, S k ≤ s → plus j (eighth M) ≤ s →
      Thin (fun x => G x ∧ ¬signal r d c R v i s (visible g x)) k := by
  obtain ⟨B,j,h,b⟩ := high_cap v₀
  refine ⟨j,fun s l m => ?_⟩
  let n := widthOf v i s
  have e : S k ≤ n := ll l (leQ _ _)
  obtain ⟨C,u,p⟩ := b s (ll (leP _ _) m)
  have t := neg_tape sol z (later d n) h p r g
  have q : eighth M ≤ cut s j := by
    obtain ⟨k,y⟩ := apart m
    rw [y,add_assoc,cut_plus]
    exact leP _ _
  apply ((cheaper (time_loss a n) e).either (cheaper t (ll e (leP _ _)))).sub
  rintro x ⟨f,l⟩
  by_cases y : accurateAt r (eight (pow d)) R g J (tapeTime d n) n x
  · exact .inr ⟨y,fun o => l (forces_signal r sol _ u q o)⟩
  exact .inl ⟨f,y⟩

def allowance (i : N M) := S (plus (S (eighth M)) (S i))
def answer (r : Rays M) (d : N M) (c : Coins m) (R : Op M) (j : N M) :=
  signal r d c R (hi (lo j)) (lo (lo j)) (allowance j)

theorem answer_test (r : Rays M) (d : N M) (sol : Solves c p q R) :
    Test (answer r d c R) :=
  signal_test r d sol ident.left.right ident.left.left ((kon _).add ident.succ).succ

def says (r : Rays M) (d : N M) (c : Coins m) (R : Op M) (i : N M) (Y : Real M) :=
  ∃ j, answer r d c R (cp i j) Y

theorem says_test (r : Rays M) (d : N M) (sol : Solves c p q R) :
    Test (says r d c R) := by
  apply Test.ex (F:=fun i j => answer r d c R (cp i j))
  apply (answer_test r d sol).congr
  intro i x
  rw [full_pair]

end Energy

end Shift
end Lottery
end Listing
end RR.Internal

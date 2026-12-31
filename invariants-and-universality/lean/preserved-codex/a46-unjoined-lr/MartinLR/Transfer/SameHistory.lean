import MartinLR.Transfer.History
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


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
open Register Register.Sequence
variable {m' n' q' : N M}
open CDF.Kernel
variable (key : Computes C.o (IU823FO.bit C.K))
variable {S' U'' : Fn M}
namespace Forecast
variable {R R'₀ : Real M} {R₂ R₃ : Γ → Real M} {δ : Fn M} {V' : N M → Move M}

def Match (V : N M → Move M) (n : N M) (T U : Real M) :=
  ∀ i, i<n → ∀ r, Changed V i r → lane r T=lane r U

def Definable (V : N M → Move M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I B : Γ → N M}, Num A I → Num A B →
    IU823FO.D A (fun z => Changed V (I z) (B z))

theorem matchD (v : Definable V') (T U : Real M) (n : Num A I) :
    IU823FO.D A (fun z => Match V' (I z) T U) := by
  let i := Num.norm (IU823FO.V.last A)
  let r := Num.norm (IU823FO.V.last A.up)
  exact IU823FO.D.allN ((i.lt n.up).imp (IU823FO.D.allN ((v i.up r).imp
    (equalD (laneD r (RV.const T)) (laneD r (RV.const U))))))

include y' key in
theorem definable (f : Fn M) (R : Real M) : Definable (program J O f R) := by
  intro Γ A I B i b
  let a := (FnV.fixed (reportPC J O y' key).1).call i
  exact (touchesD (valueD a (RV.const R) (RV.const R)) b).congr fun _ => touches_iff J O y' key f _ _ _ _

theorem prior (a : Run K δ V' m R T) (b : Run K δ V' m R U)
    (g : Match V' i T U) (p : i≤m) (u : (V' i).active) :
    ∀ r, (V' i).past r → lane r T=lane r U := by
  intro r t
  by_cases w : ∃ j, j<i ∧ Changed V' j r
  · obtain ⟨j,l,z⟩ := w
    exact g j l r z
  have h : ∀ j, j<i → ¬Changed V' j r := fun j l s => w ⟨j,l,s⟩
  exact ((a i p u).2 r t h).symm.trans ((b i p u).2 r t h)

theorem assigned_same {A : Move M} (v : Full K) (s : Move.RegularAt K δ A)
    (x : MartinLof Z R) (t : A.Accept K δ R T) (w : A.Accept K δ R U)
    (e : ∀ r, A.past r → lane r T=lane r U) (y : A.touched r) :
    lane r T=lane r U := by
  have h : Mesh.RandomRows (tally A.area A.span) Z (Register.extract K A.area A.span R) := by
    intro j _
    rw [Register.extract_lane K s.dom]
    exact BitOrder.random_lane x _
  obtain ⟨p,q⟩ := s.frozen T U e
  rw [Move.Accept,←p,←q] at w
  have g := Mesh.Trial.same (s.defined T) s.large _ h t w _
    (Register.bounded v s.dom y.1 y.2)
  rwa [Register.extract_lane K s.dom,Register.extract_lane K s.dom,
    Register.recover v s.dom y.1 y.2] at g

theorem same_run (v : Full K) (s : Sound K δ V') (d : Definable V')
    (x : MartinLof Z R) (a : Run K δ V' m R T) (b : Run K δ V' m R U) : Match V' m T U := by
  apply IU823FO.D.ind (r:=fun i => i≤m → Match V' i T U) _ _ _ m (refl _)
  · let i := Num.norm (IU823FO.V.root M)
    exact (i.le (Num.const _)).imp (matchD d T U i)
  · exact fun _ _ b => (lt0 _ b).elim
  intro i ih l j h r w
  have p := Sle.mp l
  have g := ih (le_of_lt p)
  rcases ltS.mp h with rfl|q
  · exact assigned_same v (s _ w.1) x ((a _ (le_of_lt p) w.1).1 p)
      ((b _ (le_of_lt p) w.1).1 p) (prior a b g (le_of_lt p) w.1) w.2
  exact g _ q r w

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer

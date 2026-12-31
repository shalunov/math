import Directed.PauseFence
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

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

def expiry (H : M.obj) (Y : Real M) (n : N M) :=
  minim (fun j => stage (entry M H n) 0 j Y)

def turn (b : Fn M) (t : N M) := minim (fun i => t ≤ b i)

def collision (H : M.obj) (b : Fn M) (Y : Real M) (n : N M) (X : Real M) :=
  rank X (S n) = rank (pigment (turn b (expiry H Y n))) (S n)

theorem expiryD (H : M.obj) (v : RV A x) (u : Num A p) :
    Num A (fun z => expiry H (x z) (p z)) :=
  minD (P:=fun z j => stage (entry M H (p z)) 0 j (x z))
    (stageD (entryD (V.const H) u.up) (Num.const _) (Num.norm (V.last _)) v.up)

theorem on_time (h : OpenAt (entry M H n) 0 X) (l : expiry H X n ≤ m) :
    stage (entry M H n) 0 m X := by
  apply stage_mono l
  exact (min_spec (P:=fun j => stage (entry M H n) 0 j X)
    (fun j => stageD (RV.const _) (Num.const _) j (RV.const _))
    ((IU821FO.covered _ _ _).mp h)).1

theorem turnD (h : FnV A a₀) (u : Num A p) : Num A (fun z => turn (a₀ z) (p z)) :=
  minD (P:=fun z i => p z ≤ a₀ z i) (u.up.le (h.up.call (Num.norm (V.last _))))

theorem turn_spec (h : Inside b) (l : ∀ i, i ≤ b i) (t : N M) :
    t ≤ b (turn b t) ∧ ∀ i, i < turn b t → b i < t := by
  have v := min_spec (P:=fun i => t ≤ b i)
    (fun i => (Num.const _).le ((FnV.fixed h).call i)) ⟨t,l t⟩
  exact ⟨v.1,fun i p => by
    rcases (total t (b i)) with q|q
    · exact (v.2 _ p q).elim
    exact q⟩

theorem collisionD (H : M.obj) (d : FnV A a₀) (v : RV A x) (u : Num A p) (s : RV A y) :
    D A (fun z => collision H (a₀ z) (x z) (p z) (y z)) :=
  let j := turnD d (expiryD H v u)
  (rankD s u.s).eq (rankD (atomD j.lo.pred j.hi) u.s)

theorem rank_thin (X : Real M) (n : N M) : Thin (fun Y => rank Y n = rank X n) n := by
  have d : Region M (fun Y => rank Y n = rank X n) :=
    fun y => (rankD y (Num.const _)).eq (Num.const _)
  apply clopen_thin d (fun _ _ e t => (rank_agree e).symm.trans t)
  apply stretch_mono
  apply (size_card d n).le (segment_card 1) (inside_const 0) (fun _ _ => one_pos)
  rintro _ _ ⟨Y,rfl,p⟩ ⟨Z,rfl,q⟩ _
  exact rank_inj (p.trans q.symm)

end Game

end Observation

end Directed

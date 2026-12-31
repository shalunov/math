import Directed.BankTie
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
open LeastPredecessor.Internal IU8114.Finite FirstJump.Minima.Internal _root_.Edge
variable {T₀ : N M → N M → Real M → Prop}

def okDigit (U : Real M) (T₀ : N M → N M → Real M → Prop) (f : Fn M) (k w : N M) :=
  Reaches U 0 k (lo w) (lo (hi w)) ∧
    prefixWitness T₀ f k (S (lo w)) (lo (hi (hi w))) (hi (hi (hi w)))

theorem okDigitPC (d : Stages X T₀) (q : Computes (bit (jump X)) f) (c : CE (jump X) U) :
    Check (bit (jump X)) (fun i => okDigit U T₀ f (lo i) (hi i)) := by
  obtain ⟨g,v,u⟩ := c
  have s : Computes (bit (jump X)) (charge U 0) :=
    (show (fun i => hi (g i)) = charge U 0 from funext fun i => (u i).2) ▸ v.right
  have e : Computes (bit (jump X)) (fun i => IU823FO.tab (lo (hi (hi (hi i)))) f) :=
    Computes.tab (r:=fun _ => f) ident.right.right.right.left (q.ap ident.right)
  unfold okDigit prefixWitness Reaches
  apply (Check.le (shiftPC ident.right.left ident.right.right.left)
    (shiftPC (s.ap ident.right.right.left) ident.left)).both
  apply Check.both _ (Check.le (shiftPC ident.right.right.right.right.succ ident.left)
    (shiftPC ident.right.left.succ ident.right.right.right.left))
  apply ((firstCap_jump d).pre (e.pair
    (ident.right.right.right.left.pair ident.right.right.right.right))).congr
  intro i
  simp only [lo_cp,hi_cp]

theorem bank_name (ad : AD M) (d : Stages X T₀) (q : Computes (bit (jump X)) f)
    (u : bankSpec U T₀ f) (z : ∀ i, _root_.Edge.cheap T₀ (f i) (S i))
    (c : CE (jump X) U) : IU8111.Named (jump X) U := by
  by_cases h : ∃ k n, exactMass U k n
  · obtain ⟨_,_,v⟩ := h
    exact exact_name v _
  have a (k) : ∃ w, okDigit U T₀ f k w := by
    obtain ⟨b,⟨t,p⟩,v⟩ := exists_digit U k
    have e : ¬∀ j n, stretch n k < stretch (S b) j → ∃ t, Reaches U 0 j n t :=
      fun g => h ⟨k,S b,v,g⟩
    obtain ⟨m,g⟩ := Classical.not_forall.mp e
    obtain ⟨n,y⟩ := Classical.not_forall.mp g
    obtain ⟨l,w⟩ := not_imp.mp y
    refine ⟨cp b (cp t (cp (plus m k) (stretch n k))),?_⟩
    simp only [okDigit,lo_cp,hi_cp]
    exact ⟨p,prefixWitness_of_smaller d q.1 u (smaller_cap w) l⟩
  obtain ⟨g,y,p⟩ := choose_check (okDigitPC d q c) a
  refine ⟨_,y.left,fun k => ⟨⟨_,(p k).1⟩,?_⟩⟩
  exact cap_scale (cap_of_firstCap ad d q.1 u z (p k).2.1) (p k).2.2

end Game

end Observation

end Directed

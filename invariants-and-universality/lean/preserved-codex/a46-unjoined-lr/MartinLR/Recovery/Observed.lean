import MartinLR.Recovery.Settled
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
variable {I J K : Γ → N M} {C : Γ → Real M}

open FirstJump.Coding.Internal (Later finite_later Binary)
variable {o R R' u' r' s' y' : Real M} {e g m : N M} {R₀ T Y : Γ → Real M}

open FirstJump
variable {β C₀ τ μ : Real M → Real M}

def Together (o z : Real M) (e g n w : N M) (R : Real M) :=
  ∃ x y r, Moves R y z ∧ MartinLof x y ∧ Finite.Implements (join o R) e (bit r) ∧
    NearFull (fun s => level (join r s) g n y) w

theorem together (t : Success a β C₀ τ μ i x (join z b) o e R) (n : N M) :
    Together o z e (lo (lo i)) n (hi i) R := by
  obtain ⟨v,r,u,_,m,q⟩ := t
  have d := (lift_join ..).mp v
  rw [even_join] at d
  rw [←join_parts (μ (Coding.Internal.v a x R))] at m
  refine ⟨_,_,r,d.1,(vanLambalgen.mp m).1,u,near_mono q ?_⟩
  exact fun _ g => (g.2 n).1

theorem near_table (p : NearFull (Together o z e g n w) i) :
    ∃ k m l, Correct z k (table m l) ∧ NearFull (Observed o e g n w k m l) i := by
  have q : Inside (id : N M → N M) := graph_exists (Num.norm (V.root M))
  have t (R) (p : Together o z e g n w R) : ∃ k, Assured o z e g n w k R := by
    obtain ⟨_,_,_,v,b,u,h⟩ := p
    obtain ⟨m,d⟩ := inner_modulus u h
    exact assure v b d
  obtain ⟨k,u⟩ := near_compact p (assuredD o z e g n w) (assured_nested o z e g n w) q
    (assured_local o z e g n w) t
  have r : Inside (fun k : N M => ev (ev k)) := by
    let m := Num.norm (V.root M)
    exact graph_exists ((m.add m).add (m.add m))
  have l (R) (h : Together o z e g n w R ∧ Assured o z e g n w k R) :
      ∃ m, Settled z k m R := by
    obtain ⟨_,_,_,b,v,_⟩ := h.1
    obtain ⟨m,q⟩ := stable_at b v k
    exact ⟨m,_,q⟩
  obtain ⟨m,h⟩ := near_compact u (settledD z k) (settled_nest z k) r (settledL z k) l
  exact ⟨k,_,_,selector_correct z k m,near_mono h (fun _ p => observed p.1.2 p.2)⟩

theorem high_observation (p : NearFull (Success a β C₀ τ μ i x (join z b) o e) w)
    (n : N M) :
    ∃ k m l, Correct z k (table m l) ∧
      NearFull (Observed o e (lo (lo i)) n (hi i) k m l) w :=
  near_table (near_mono p (fun _ t => together t n))

end Triangle
end MartinLR.Recovery

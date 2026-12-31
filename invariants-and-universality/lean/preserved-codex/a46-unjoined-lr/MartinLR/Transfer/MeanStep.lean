import MartinLR.Transfer.MeshAverage
import MartinLR.Transfer.WeightedGraph

/-! One backwards step of chronological averaging. The letter Y
denotes the output already available to the parameter calculation. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 330000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy

namespace Register
variable {K : Real M} {U W : N M → Prop} {i j r k l m n h y : N M} {f b g o : Fn M}

open CDF.Kernel
variable {T T' Y R X Z : Real M} {I J : Γ → N M} {X' Y' : Γ → Real M}

variable {a b' u q t : N M} {P Q : Fn M} {W' : N M → Fn M}
  {F : Real M → N M}

open Mesh
variable {G : Real M → N M} {d θ μ : N M} {s : Prop}

theorem lifted (r : Inside P) (q : Inside Q) (p : 2≤d) (g' : Inside g) (k : N M)
    (u : ∀ R B, Trial.Map h n d g θ s R B →
      a*(Q (pack (n+k) B h)*Q (pack (n+k) B h)) ≤ μ*P (pack (n+k) R h)) :
    let t := count (n+k) h
    d*d*(a*(sigma t Q*sigma t Q)) ≤ (d*d+1)*(μ*(sigma t P*t)) := by
  by_cases z : θ=0
  · have m : ∀ i, i<count (n+k) h → a*(Q i*Q i) ≤ μ*P i := by
      intro i e
      obtain ⟨R,rfl⟩ := represented e
      exact u R R (by rw [Trial.Map,ite_eq_left z]; exact fun _ _ => rfl)
    exact ll (mul_lle _ (Comparison.plain r q m)) (mul_rle (leP _ _) _)
  simp only [Trial.Map,ite_eq_right z] at u
  exact Comparison.exact_bound (Block.portionD g' θ) r q p s k u

theorem mean_step (v : Full K) (w : LocalPred M U)
    (e : Measured F) (z : Window k F) (e' : Measured G) (z' : Window k G)
    (p : 2≤d) (g' : Inside g)
    (u : ∀ R B, Trial.Map (tally U l) n d g θ s R B →
      a*(F (replace K U l B Y)*F (replace K U l B Y)) ≤ μ*G (replace K U l R X)) :
    let t := count (n+k) (tally U l)
    d*d*(a*(mean K U l (n+k) F Y*mean K U l (n+k) F Y)) ≤
      (d*d+1)*(μ*(mean K U l (n+k) G X*t)) := by
  have t : k≤n+k := by rw [show n+k=k+n by grind];exact leP _ _
  have i := Num.norm (V.root M)
  have r : Inside (fun i => G (put K U l (n+k) i X)) :=
    graph_exists (e' (putD K w _ _ i (RV.const _)))
  have q : Inside (fun i => F (put K U l (n+k) i Y)) :=
    graph_exists (e (putD K w _ _ i (RV.const _)))
  apply lifted (h:=tally U l) (n:=n) (s:=s) (θ:=θ) r q p g' k
  intro R B m
  rw [z _ _ (prefix_write v w t l B Y),z' _ _ (prefix_write v w t l R X)]
  exact u _ _ m

end Register
end MartinLR.Transfer

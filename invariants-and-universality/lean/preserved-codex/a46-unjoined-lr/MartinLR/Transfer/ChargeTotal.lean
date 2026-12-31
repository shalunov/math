import MartinLR.Transfer.PerSlot

/-! Sum at most P times K assignments per group, in arbitrary
chronological order. Multiplicities refer to model-internal counts. -/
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
variable {G : Real M → N M} {d θ μ s s' t' : N M} {L L' : Real M → Real M → Prop}
  {c : Coins r} {D E : Γ → N M}

namespace Bill
variable {D₀ : N M} {S₀ : Fn M}

theorem member (d : Inside g) (p : i<n) : g i≤sigma n g := by
  have u := CDF.prefix_le d (Sle.mpr p)
  rw [sigmaS d] at u
  exact ll (leQ _ _) u

theorem total_fee (w : Inside S₀) (b : Inside g) (d : LocalPred M U)
    (j : ∀ q, q+2 ≤ 4*S₀ q)
    (z : ∀ q, tally (fun i => g i=q ∧ U i) n ≤
      Rates.samples (S₀ q)*Rates.countTrials (S₀ q)) :
    ∃ f t, Inside f ∧ 0<t ∧ 2*sigma n f≤t ∧
      ∀ i, i<n → U i → f i*(Rates.invDelta (S₀ (g i))*Rates.invDelta (S₀ (g i)))=t := by
  let m := S (sigma n g)
  have h (i) (e : i<n) : g i<m := ltS.mpr (member b e)
  have l : Inside (fun i => depth (S₀ i)) := fnProd (inside_const _) w
  let D := sigma m (fun i => depth (S₀ i))+m
  have a (q) (u : q<m) : depth (S₀ q) ≤ D := ll (member (g:=fun i => depth (S₀ i)) l u) (leP _ _)
  let v := fee D S₀
  let X := Trials.gift g v U
  let f := Trials.reward g v U
  have e : Inside v := fee_in w _
  refine ⟨f,pow D,Trials.reward_in b e d,pow_pos _,?_,?_⟩
  · have y : sigma n f = sigma m (fun q => sigma n (X q)) := (Trials.paid b e d h).symm
    rw [y]
    apply sum_bound (Block.Table.sums (Trials.gift_table b e d) n) (leQ _ _)
    intro q u
    have r := Trials.row b e d n q
    simp only [←Counting.mul_eq,Limit.mul_bridge] at r
    rw [r]
    exact ll (mul_lle 2 (mul_lle _ (z q))) (price (a _ u) (j _))
  intro i p r
  rw [show f i=v (g i) from ite_eq_left r]
  exact share (a _ (h _ p))

theorem schedule {V : N M → Real M → Real M → Prop}
    (v : Full K) (h : k≤c.width) (p : RelD V) (o : ∀ X, V 0 X X)
    (w : Inside S₀) (b : Inside g) (d : LocalPred M U) (j : ∀ q, q+2 ≤ 4*S₀ q)
    (z : ∀ q, tally (fun i => g i=q ∧ U i) n ≤
      Rates.samples (S₀ q)*Rates.countTrials (S₀ q))
    (blank : ∀ i, i<n → ¬U i → ∀ X Y, V i X Y → V (S i) X Y)
    (step : ∀ i, i<n → U i →
      ∃ (W : N M → Prop) (l m : N M), LocalPred M W ∧ cp l (m+k) ≤ c.width ∧
        2≤Rates.invDelta (S₀ (g i)) ∧
        ∀ X Y, V i X Y → ∃ (f : Fn M) (θ : N M) (side : Prop), Inside f ∧
          ∀ R B, Trial.Map (tally W l) m (Rates.invDelta (S₀ (g i))) f θ side R B →
            V (S i) (replace K W l R X) (replace K W l B Y)) :
    Estimate c k (V n) 1 2 := by
  obtain ⟨f,t,e,a,l,r⟩ := total_fee w b d j z
  apply iterate v h p o e a l
  intro i y
  by_cases x : U i
  · obtain ⟨W,l,m,r',y',i',t'⟩ := step i y x
    exact .inr ⟨W,l,m,_,r',y',i',.inl (r _ y x).symm,t'⟩
  exact .inl (blank _ y x)

end Bill
end Register
end MartinLR.Transfer

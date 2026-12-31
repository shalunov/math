import MartinLR.Transfer.MixEstimate

/-! Integer trial charges share a common dyadic denominator on any
finite initial segment. No restriction on the number of dummy slots. -/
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

def depth (s : N M) := 32*s
def fee (D₀ : N M) (S₀ : Fn M) (q : N M) := Trials.credit D₀ (depth (S₀ q))

theorem fee_in (w : Inside S₀) (D₀) : Inside (fee D₀ S₀) :=
  graph_exists ((FnV.fixed (Trials.credit_in D₀)).call
    (timesD (Num.const _) ((FnV.fixed w).call (Num.norm (V.root M)))))

theorem share (l : depth (S₀ q) ≤ D₀) :
    fee D₀ S₀ q*(Rates.invDelta (S₀ q)*Rates.invDelta (S₀ q))=pow D₀ := by
  have e : Rates.invDelta (S₀ q)=pow (16*S₀ q) := by
    unfold Rates.invDelta; simp only [←Counting.mul_eq,Limit.mul_bridge];rfl
  rw [e]
  rw [←powPlus,show 16*S₀ q+16*S₀ q=depth (S₀ q) by unfold depth;grind,
    fee,Trials.credit,←powPlus,
    show IU823FO.cut D₀ (depth (S₀ q))+depth (S₀ q)=D₀ from (comm _ _).trans (CDF.restore l)]

theorem eq_cost (s : N M) :
    pow (4*s)*Rates.samples s*Rates.countTrials s=Rates.invDelta s*Rates.invDelta s := by
  have e := Rates.square_cost s
  simp only [←Counting.mul_eq,Limit.mul_bridge] at e
  exact e

theorem pair_power (q : N M) : pow (S q)*2=pow (q+2) := by
  rw [←show pow (S q)*pow 1=pow (q+2) by rw [←powPlus,succ_add];congr 1;grind,Rates.two]; rfl

theorem price (l : depth (S₀ q) ≤ D₀) (v : q+2 ≤ 4*S₀ q) :
    2*(fee D₀ S₀ q*(Rates.samples (S₀ q)*Rates.countTrials (S₀ q))) ≤
      Trials.credit D₀ (S q) := by
  let s := S₀ q
  have y : 4*s ≤ depth s := by
    rw [depth,show 32*s=4*s+28*s by grind];exact leP _ _
  have r := ll v (ll y l)
  have w : S q≤D₀ := ll (le_of_lt (next (S q))) (ll (.inl (show S (S q)=q+2 by
    rw [succ_add,succ_add];grind)) r)
  apply dropL (pow_pos (S q))
  rw [Trials.credit,←powPlus,CDF.restore w,←share l,←eq_cost]
  let f := fee D₀ S₀ q
  let t := Rates.samples s*Rates.countTrials s
  rw [show pow (S q)*(2*(f*t))=pow (q+2)*(f*t) by rw [←pair_power];grind,
    show f*(pow (4*s)*Rates.samples s*Rates.countTrials s)=pow (4*s)*(f*t) by unfold t;grind]
  exact mul_rle (Radius.pow_mono v) _

theorem sum_bound (d : Inside f) (r : n≤D₀)
    (p : ∀ q, q<n → 2*f q ≤ Trials.credit D₀ (S q)) :
    2*sigma n f ≤ pow D₀ := by
  apply ll (leP _ (Trials.credit D₀ n))
  apply IU823FO.D.ind (r:=fun i => i≤n →
    2*sigma i f+Trials.credit D₀ i ≤ pow D₀) _ _ _ n (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (((timesD (Num.const _) (sigmaD i (FnV.fixed d))).add
      ((FnV.fixed (Trials.credit_in _)).call i)).le (Num.const _))
  · intro _
    rw [sigma0 d,Trials.credit,show IU823FO.cut D₀ 0=D₀ by
        simpa only [comm (0:N M) D₀,p0] using cut_plus (0:N M) D₀]
    exact .inl (by grind)
  intro i y t
  rw [sigmaS d,plus_eq,show 2*(sigma i f+f i)+Trials.credit D₀ (S i)=
    2*sigma i f+(2*f i+Trials.credit D₀ (S i)) by grind]
  exact ll (monoR _ (ll (monoL _ (p _ (Sle.mp t))) (Trials.half (next i) (ll t r))))
    (y (le_of_lt (Sle.mp t)))

end Bill
end Register
end MartinLR.Transfer

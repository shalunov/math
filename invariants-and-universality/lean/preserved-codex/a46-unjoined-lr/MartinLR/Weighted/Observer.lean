import MartinLR.Weighted.Systems
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}

open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {U P τ : Process M} {e C : N M} {L : Real M → Table M}

/-- The price table uses the *input* oracle X joined with the tape. A
single machine e enumerates precisely its increments on every tape. -/
structure Observer (X : Real M) (L : Real M → Table M) (e : N M) : Prop where
  semi : ∀ r, Semimeasure (join X r) (L r)
  code : ∀ r, Codes (join X r) (L r) e
  measurable : ∀ s, Scalar (fun n r => L r n s)
  prior : ∀ s n, Window n (fun r => L r n s)

def weights (L : Real M → Table M) (s : N M) : Process M := fun n r => L r n s

/-- The terminal payoffs on each tape may be a restriction of the true
ranks. In particular this allows setting all payoffs to zero off a good set. -/
def RankSample (X : Real M) (U : Process M) (C h : N M) :=
  ∀ r, (∀ i, i < h → U i r = 0) ∨ ∃ Z G, Inside G ∧
    Summable (universal (join X r)) Z G C ∧
    ∀ i, i < h → U i r ≤ look (G i) (Cyl Z i)

theorem Observer.cost (a : Observer X L e) (f : Scalar U) (b : RankSample X U C h)
    (s : N M) (r : Real M) :
    partialSum (charged U (weights L s)) h r ≤ stretch (stretch C (S e)) s := by
  have p : Inside (fun i => charged U (weights L s) i r) :=
    graph_exists (chargeD f (a.measurable s) (Num.norm (V.root M)) (RV.const _))
  rcases b r with z|⟨Z,G,g,u,t⟩
  · have j := (kon (o:=Null M) 0).1
    apply ll (b:=sigma h (fun _ => 0))
    · exact sigma_mono p j fun i l => .inl (by unfold charged; rw [z i l,times0])
    have v := sigma_times 0 j h
    simp only [times0] at v
    rw [v]
    exact zle _
  · apply ll _ (uniform_paid g (a.semi r) (a.code r) u h s)
    exact sigma_mono p ((a.semi r).comp.costIn g Z s)
      fun i l => Grid.scaled_mono (t i l) _

/-- Equation (5) at every model finite resolution. Besides the denominator
2^s for the prices, each of integration and conditional expectation brings
one denominator m. There is no dependence of the bound on τ or h. -/
theorem stopped_budget (c : Coins m) (a : Observer X L e)
    (f : Scalar U) (b : RankSample X U C h) (t : Scalar τ)
    (v : ∀ i, i < h → Window c.width (U i))
    (q : ∀ i, i < h → Stop c i (τ i)) (s : N M) :
    Energy.mass c (partialSum (charged (halted c U τ) (weights L s)) h) ≤
      times m (times m (stretch (stretch C (S e)) s)) := by
  rw [stopping_system (P:=weights L s) c f (a.measurable s) t v (fun i _ => a.prior s i) q]
  exact left_mono _ (mass_mono c (Scalar.row (sumD (chargeD f (a.measurable s))) h)
    (constM _) (a.cost f b s))

end MartinLR.Weighted

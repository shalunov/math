import MartinLR.Transfer.StepEstimate

/-! Internal iteration. Charge an assignment of inverse tilt d one
d-squared-th of the budget. The retained factor is bounded below by
one half whenever the charges spend at most half the budget. -/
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

theorem remains (b : 0<t) (p : 2*a ≤ t) :
    0<IU823FO.cut t a ∧ t≤2*IU823FO.cut t a := by
  rw [show 2*a=a+a by grind] at p
  have r := CDF.restore (ll (leP a a) p)
  have v : a≤IU823FO.cut t a := drop_add (ll p (.inl r.symm))
  have g := monoL (IU823FO.cut t a) v
  rw [plus_eq,plus_eq,r,show IU823FO.cut t a+IU823FO.cut t a=2*IU823FO.cut t a by grind] at g
  refine ⟨?_,g⟩
  apply (zle _).resolve_left
  intro e
  rw [←e,show 2*(0:N M)=0 by grind] at g
  exact nlt g b

theorem advance_cost (u : a+b'≤t) (m : t≤b'*(d*d)) :
    IU823FO.cut t (a+b')*(t*(d*d+1)) ≤ t*(IU823FO.cut t a*(d*d)) := by
  let q := IU823FO.cut t (a+b')
  let p := IU823FO.cut t a
  have h : a+b'+q=t := CDF.restore u
  have g : a+p=t := CDF.restore (ll (leP _ _) u)
  have x : p=b'+q := cancel (show plus a p=plus a (b'+q) by rw [plus_eq,plus_eq]; grind)
  have y := ll (ll (leQ _ _) (.inl h)) m
  change q*(t*(d*d+1)) ≤ t*(p*(d*d))
  rw [x,show q*(t*(d*d+1))=t*(q*(d*d)+q) by grind,
    show t*((b'+q)*(d*d))=t*(q*(d*d)+b'*(d*d)) by grind]
  exact mul_lle _ (monoR _ y)

def Update (K : Real M) (c : Coins r) (k t a : N M)
    (L L' : Real M → Real M → Prop) :=
  (∀ X Y, L X Y → L' X Y) ∨
  ∃ (U : N M → Prop) (l n d : N M), LocalPred M U ∧ cp l (n+k)≤c.width ∧
    2≤d ∧ t≤a*(d*d) ∧
    ∀ X Y, L X Y → ∃ (g : Fn M) (θ : N M) (side : Prop), Inside g ∧
      ∀ R B, Trial.Map (tally U l) n d g θ side R B →
        L' (replace K U l R X) (replace K U l B Y)

theorem iterate {V : N M → Real M → Real M → Prop}
    (v : Full K) (h : k≤c.width) (p : RelD V) (o : ∀ X, V 0 X X)
    (e : Inside f) (b : 0<t) (m : 2*sigma n f ≤ t)
    (step : ∀ i, i<n → Update K c k t (f i) (V i) (V (S i))) :
    Estimate c k (V n) 1 2 := by
  have B (j) (r : j≤n) := remains b (ll (mul_lle 2 (CDF.prefix_le e r)) m)
  have y : Estimate c k (V n) (IU823FO.cut t (sigma n f)) t := by
    apply IU823FO.D.ind (r:=fun i => i≤n → Estimate c k (V i) (IU823FO.cut t (sigma i f)) t)
      _ _ _ n (refl _)
    · let i := Num.norm (IU823FO.V.root M)
      exact (i.le (Num.const _)).imp (estimateD c k p i
        ((Num.const _).cut (sigmaD i (FnV.fixed e))) (Num.const _))
    · intro _
      rw [sigma0 e,show IU823FO.cut t 0=t by simpa only [comm (0:N M) t,p0] using cut_plus (0:N M) t]
      exact diagonal c k t o
    intro i ih j
    have u := le_of_lt (Sle.mp j)
    have w := ih u
    have z := (B _ u).1
    have a := CDF.restore (ll (leP _ _) (ll (.inl (show sigma (S i) f+sigma (S i) f=
      2*sigma (S i) f by grind)) (ll (mul_lle 2 (CDF.prefix_le e j)) m)))
    rw [sigmaS e,plus_eq] at a ⊢
    have y := ll (leP _ _) (.inl a)
    rcases step i (Sle.mp j) with g|⟨U,l,m,d,r,c',p',q,g⟩
    · apply w.weaken z g
      have r : sigma i f+IU823FO.cut t (sigma i f)=t :=
        CDF.restore (ll (leP _ _) y)
      have i' : IU823FO.cut t (sigma i f+f i)≤IU823FO.cut t (sigma i f) := by
        apply drop_add (a:=sigma i f)
        rw [plus_eq,plus_eq,r]
        exact ll (monoL _ (leP _ _)) (.inl a)
      rw [show t*IU823FO.cut t (sigma i f)=IU823FO.cut t (sigma i f)*t by grind]
      exact mul_rle i' _
    exact w.step v r h c' p' z (advance_cost y q) g
  exact y.weaken (B _ (refl _)).1 (fun _ _ => id)
    (ll (.inl (show 1*t=t by grind)) (B _ (refl _)).2)

end Register
end MartinLR.Transfer

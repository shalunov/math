import MartinLR.Passage.Union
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
variable {C e l : N M} {L : Real M → Table M}

variable {H : Reports M} {F U : Process M} {c₀ : Coins m} {k₀ d₀ : N M}

/-- A finite-resolution realization of the given tables over one
length. The approximation is allowed to cover additional words. -/
def Covers (H : Reports M) (t : N M) (c : Coins m) (U : Process M) (n k d : N M) :=
  ∀ i w l x, i ≤ n → n ≤ l → l ≤ t → H n i w l x →
    lists U n k (plus d c.width) i w l x
def Realized (H : Reports M) :=
  ∀ t, ∃ m, ∃ c : Coins m, t ≤ c.width ∧ ∀ n, n < t → ∃ F U k d,
    FiniteLaw c F U n k d ∧ Covers H t c U n k d

theorem Tables.width_le (a : Tables H) (p : Scalar U) (y : t ≤ c₀.width)
    (b : Covers H t c₀ U n k₀ d₀) (u : s ≤ n) (r : Real M) :
    seenWidth H t n s r ≤ allWidths c₀ U n k₀ (plus d₀ c₀.width) s r := by
  let E := fun w => ever c₀ n (lists U n k₀ (plus d₀ c₀.width) s w) r
  have h : LocalPred M E := by
    intro Γ A i w
    let l := Num.norm (V.last A)
    exact D.exN (((Num.const _).le l).and ((l.le (Num.const _)).and
      (listsD p _ _ _ (Num.const _) w.up l (RV.const _))))
  change _ ≤ sigma (alphabet n) (fun i => if E i then 1 else 0)
  rw [tally_eq]
  apply tally_mono (fun w => a.occursD (Num.const t) (Num.const n) (Num.const s) (RV.const r) w) h
  rintro w _ ⟨l,d,v,g⟩
  exact ⟨l,d,ll v y,b _ _ _ _ u d v g⟩

theorem Tables.conditional_mean (a : Tables H) (y : t ≤ c₀.width)
    (z : FiniteLaw c₀ F U n k₀ d₀) (b : Covers H t c₀ U n k₀ d₀)
    (v : Observer X L e) (s : N M) :
    dot c₀ (earlyQ H t n) (weights L s n) ≤
      stretch (times (ev (three M)) (Energy.mass c₀ (weights L s n))) (ev n) := by
  have w : Measured (weights L s n) := Scalar.row (v.measurable s) n
  apply ll _ (z.mean w (v.prior s n))
  have d : Scalar (allWidths c₀ U n k₀ (plus d₀ c₀.width)) := widthsD _ z.encoded _ _ _
  apply dot_le c₀ (Scalar.row (rowCodes.atTime a.earlyD t) n)
    (Scalar.row (sumD (dyadicD d n)) _) w
  exact fun x => width_mono (a.stageRow t n) d _ _ (fun _ l => a.width_le z.encoded y b l x)

/-- N_{n,j} is the count over the entire tail of levels l ≥ n. All
admissible input programs have finite Q cost on the same conull set. -/
theorem width_conull (ad : AD M) (X : Real M) (a : Tables H) (w : Realized H) (l : N M) :
    Thin (fun x => ¬simultaneousPaid X (finalQ H) x) l := by
  apply simultaneous_limit ad X a.earlyD a.finalD a.early_mono
    (fun t i _ => a.localCost t i) a.reaches _ l
  intro e L v
  refine ⟨ev (three M),fun t => ?_⟩
  obtain ⟨m,c,d,b⟩ := w t
  refine ⟨m,c,d,?_⟩
  rw [price_target,←power_right,Grid.chain,times_comm m,←Grid.chain]
  refine width_system (P:=weights L t) c (rowCodes.atTime a.earlyD t) (v.measurable t) ?_ (fun r => (v.semi r).bound t t)
  intro i g
  obtain ⟨F,U,k,h,z,j⟩ := b i g
  exact a.conditional_mean d z j v _

end MartinLR.Weighted

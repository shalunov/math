import MartinLR.Grid.Prefix
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 265000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
open FirstJump.Minima.Internal
variable {w X Z A' d' D : Real M} {e C : N M}

namespace Tree
variable (T : Tree M)
def lengths (i : N M) := (T.row i).n

/-- Completed entries appear in a positive search. T.last is the
    terminal length index, never included in the charged sum. -/
structure Tickets (f : Fn M) (k : N M) : Prop where
  internal : Inside T.lengths
  longer : ∀ i, i < T.last → T.lengths i < T.lengths (S i)
  appears : ∀ i, i < T.last →
    T.len i*pow (T.depth i) = pow T.p*T.root ∧
    ∃ s p, Issue.read f s k p = cp 1 (cp (T.lengths i) (T.depth i))

/-- c is a rational upper bound on B+Q in units of 1/T.q.
    No computation of that bound from the reporting oracle is used. -/
def Prices (L : Weighted.Table M) (C : N M) :=
  ∃ c : Fn M, Inside c ∧ (∀ i, i < T.last → T.cost i ≤ c (T.lengths i)) ∧
    Issue.FiniteCost L c C T.q

theorem cost_bound (u : Issue.Search w f)
    (data : T.Data (join w X) Z D e (S k))
    (v : T.Tickets (Issue.run f X) k)
    (g : T.Prices (fun n s => Issue.prefixTable f (Cyl X n) s) C) :
    T.CostBound (2*C) (S k) := by
  obtain ⟨E,h⟩ := u.valid X
  simp only [u.prefix] at g
  obtain ⟨c,b,y,r⟩ := g
  unfold CostBound
  let a := 2*(S k*S (S k))*(pow T.p*T.root)
  rw [show 2*C*(S k*S (S k))*(pow T.p*T.root)*T.q = a*C*T.q by unfold a;grind]
  apply Issue.price_sum (u.semi X) data.lenIn v.internal data.costIn b v.longer y _ r
  intro i hi
  obtain ⟨z,s,p,t⟩ := v.appears i hi
  exact Issue.lower (Issue.runPC u.comp X) h t z
end Tree

/-- P is a single effective table on finite words. Its budget holds
    simultaneously on every tape, while the prices are used only at
    the actual tape X. All quantifiers over lengths and stages are in M. -/
theorem priced_estimates (u : Issue.Search w f) (g : RandomMinimum (join w X) Z)
    (z : MartinLof A' Z) (y : MartinLof d' D) :
    ∃ P : Weighted.Table M, Weighted.Effective w P ∧
      (∀ Y, Weighted.Semimeasure (join w Y) (fun n s => P (Cyl Y n) s)) ∧
    ∃ e, (∀ d a, (∃ s, First (join w X) e d a s) ↔ a ≤ Cubical.rank Z d) ∧
    ∀ (em : Fn M), Computes (IU823FO.bit A') em → Timing em →
    ∀ (R : LeafReport d'), (∀ i, R.FromTable i) →
    ∀ C : N M, ∃ b, ∀ k, b ≤ S k →
      (∀ T : Tree M, T.Data (join w X) Z D e (S k) →
        T.Tickets (Issue.run f X) k → T.Prices (fun n s => P (Cyl X n) s) C →
        T.TimingTrace (join w X) e (S k) em → T.Fails D) ∧
      ∀ j, j < pow (R.len (S k)) → R.words (S k) j = Cyl D (R.len (S k)) →
        pow (R.exp (S k))*R.scores (S k) j ≤ R.den (S k) := by
  obtain ⟨e,m,v⟩ := estimates g z y
  obtain ⟨q,r⟩ := Issue.uniform u
  refine ⟨_,q,r,e,m,?_⟩
  intro em a t R h C
  obtain ⟨b,l⟩ := v em a t R h (2*C)
  refine ⟨b,fun k p => ⟨?_,(l _ p).2⟩⟩
  intro T d i c
  exact (l _ p).1 _ d (T.cost_bound u d i c)
end Schedule

end MartinLR.Grid

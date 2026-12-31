import MartinLR.Grid.Reports
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 140000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
open FirstJump.Minima.Internal
variable {X Z A' d' D : Real M}
namespace LeafReport
variable (R : LeafReport X)

/-- Reports for non-leaf identifiers contain zero numerators. A leaf
    uses a full list and one clopen event per word. Each fair outcome
    accepts at most 2^h words. -/
def FromTable (i : N M) :=
  (∀ j, j < pow (R.len i) → R.scores i j = 0) ∨
  (Lists (Level (R.len i)) (pow (R.len i)) (R.words i) ∧ 0 < R.den i ∧
    ∃ h, 8*(i+R.exp i+h+4) ≤ R.len i ∧
    ∃ c : Coins (R.den i), ∃ E : N M → Real M → Prop,
      ChoiceDef M E ∧
      (∀ x, sigma (pow (R.len i)) (fun j => bit (E j x)) ≤ pow h) ∧
      ∀ j, j < pow (R.len i) → R.scores i j = Energy.mass c (fun x => bit (E j x)))

theorem from_table (g : R.FromTable i) : R.Valid i := by
  rcases g with e|⟨l,d,h,b,c,E,u,t,v⟩
  · apply Or.inl
    intro j hj
    unfold High
    rw [e _ hj,←mul_eq,times_zero]
    exact lt0 _
  refine Or.inr ⟨l,d,h,b,?_⟩
  have r : Inside (R.scores i) :=
    graph_exists ((FnV.fixed R.numPC.1).call ((Num.const i).cp (Num.norm (V.root M))))
  have a : Matrix (fun j k => bit (M:=M) (E j (Energy.point c k))) :=
    fun j k => bitD (u j (Energy.pointD c k))
  have z := sigma_eq r (a.total (R.den i)) v
  rw [z,interchange a,show pow h * R.den i = R.den i * pow h from times_comm _ _]
  exact sum_cap (flip_total a _) (fun _ _ => t _)

theorem no_failure (v : ∀ i, R.FromTable i) (z : MartinLof X D) :
    ∃ a, ∀ i, a ≤ i → ∀ j, j < pow (R.len i) → R.words i j = Cyl D (R.len i) →
      pow (R.exp i)*R.scores i j ≤ R.den i :=
  R.eventual_success z (fun _ => R.from_table (v _))
end LeafReport

/-- The two distinct randoms used by scheduling. The timing test is over
    the output oracle. The leaf test uses the report oracle only. The
    actual data are checked after both oracle programs are fixed. -/
theorem estimates (g : RandomMinimum X Z)
    (z : MartinLof A' Z) (y : MartinLof d' D) :
    ∃ e, (∀ d a, (∃ s, First X e d a s) ↔ a ≤ Cubical.rank Z d) ∧
    ∀ (em : Fn M), Computes (IU823FO.bit A') em → Timing em →
    ∀ (R : LeafReport d'), (∀ i, R.FromTable i) →
    ∀ C : N M, ∃ b, ∀ k, b ≤ k →
      (∀ T : Tree M, T.Data X Z D e k → T.CostBound C k →
        T.TimingTrace X e k em → T.Fails D) ∧
      ∀ j, j < pow (R.len k) → R.words k j = Cyl D (R.len k) →
        pow (R.exp k)*R.scores k j ≤ R.den k := by
  obtain ⟨e,m⟩ := guarded_minimum g
  refine ⟨e,m,?_⟩
  intro em a h R r C
  obtain ⟨s,w⟩ := eventual_timing z a h
  obtain ⟨t,v⟩ := R.no_failure r y
  refine ⟨s+t+(C+2),fun k l => ⟨?_,v k (ll (leQ _ _) (ll (leP _ _) l))⟩⟩
  intro T p u f
  exact T.fails p m u (ll (leQ _ _) l) f (w k (ll (leP _ _) (ll (leP _ _) l)))
end Schedule

end MartinLR.Grid

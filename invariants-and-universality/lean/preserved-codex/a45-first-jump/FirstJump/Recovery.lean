import FirstJump.Effective
import FirstJump.Attainment

/-! Assembly of §6, after the coding map, transformed sections, continuous
estimates and the two probabilistic laws from §5 are supplied. -/
open Set MeasureTheory Filter
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.MissingMass (split join split_continuous)
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open FirstJump.Attainment FirstJump.Observations FirstJump.Simulation
noncomputable section
namespace FirstJump.Recovery
open scoped Classical
set_option maxHeartbeats 1300000

abbrev Event := Set ((Tape × Tape) × Tape)
abbrev Family := ℕ → Tape → Tape → Tape → Set Tape

/-- The second argument of W is the outer tape, the third the inner
tape, and the fourth is the proposed transformed real. -/
def row (W : Family) (T : Tape → Tape → Tape) (z : Tape) (n : ℕ) : Event :=
  {v | v.2 ∈ W n v.1.1 v.1.2 (T (split v.1.1).1 z)}

def innerSuccess (c : List Bool) (a : ℕ) (m : Tape → Tape) (W : Family)
    (R y : Tape) : Prop :=
  ∃ B : Set Tape, 99/100 < (conditioned c).real B ∧
    ∀ s ∈ B, ∀ n, (join (y,s),m R) ∈ actualTestLevel a n ∧
      fairHaar ((Prod.mk (join (y,s)) ⁻¹' actualTestLevel a n) \ W n R s (m R)) = 0

theorem observed_success {c p : List Bool} {a i : ℕ} {m : Tape → Tape}
    {W : Family} {P : Set (Tape × Tape)} {x z f : Tape} {J : Graph}
    {T : Tape → Tape → Tape}
    (mass : 99/100 < (conditioned p).real (winners J x z ∩ realizes f P i))
    (attains : ∀ R ∈ winners J x z, T (split R).1 z = m R)
    (inner : ∀ R y, (R,y) ∈ P → innerSuccess c a m W R y) :
    Good (conditioned p) (conditioned c) (fun R s => ∀ n,
      ((R,s),T (split R).1 z) ∈ seenEvent f i a n ∧
      fairHaar ((Prod.mk (R,s) ⁻¹' seenEvent f i a n) \
        (Prod.mk (R,s) ⁻¹' row W T z n)) = 0) := by
  refine ⟨_,mass,?_⟩
  rintro R ⟨h,y,k,v⟩
  obtain ⟨B,u,b⟩ := inner R y v
  refine ⟨B,u,fun s hs n => ?_⟩
  have e : Prod.mk (R,s) ⁻¹' seenEvent f i a n =
      Prod.mk (join (y,s)) ⁻¹' actualTestLevel a n :=
    Set.ext fun t => nested_exact i a f R s t y k n
  have w : Prod.mk (R,s) ⁻¹' row W T z n = W n R s (m R) := by
    rw [← attains R h]
    rfl
  rw [e,w,attains R h]
  exact ⟨(nested_exact i a f R s (m R) y k n).mpr (b s hs n).1,(b s hs n).2⟩

def stripIndex (l : ℕ) (p : List Bool) := Nat.pair l (Encodable.encode p)

/-- The analytic inputs at x. The level in separation precedes the
quantifier over *all* selector codes, with no bound on either length. -/
structure Laws (A : Estimates) (c : List Bool) (T : Tape → Tape → Tape) (W : Family)
    (x : Tape) : Prop where
  interior : ∀ z, MartinLofRelative x z → ∃ l, ∀ p, z ∈ A.strip (stripIndex l p)
  measurable : ∀ z, MartinLofRelative x z → Measurable (fun r => T r z)
  regular : ∀ z, MartinLofRelative x z →
    ∀ᵐ R ∂fairHaar, ContinuousAt (fun r => T r z) (split R).1
  rows : ∀ z, MartinLofRelative x z → ∀ n, MeasurableSet (row W T z n)
  lower : ∀ l p z, z ∈ A.strip (stripIndex l p) → ∀ n d,
    estimated (conditioned p) (conditioned c) fairHaar (fun R => (split R).1)
      (row W T z n) (tableAt d) ≤ A.score (stripIndex l p) (Nat.pair n d) (x,z)
  separate : ∀ l p z, MartinLofRelative x z → z ∈ A.strip (stripIndex l p) →
    ∀ w ∈ A.strip (stripIndex l p), w ≠ z → ∃ n, ∀ d,
      Matches (fun r => T r z) (tableAt d) →
      A.score (stripIndex l p) (Nat.pair n d) (x,w) < 1/10

def CompleteMinima (x : Tape) : Prop :=
  ∀ S z, Least S z → ClosedOver x S → MartinLofRelative x z →
    ActualTuringLe (jumpTape x) (join (x,z))

/-- For any one representative at x. No map choosing representatives on
the cone or on the set of tapes is in the hypotheses. -/
theorem recover {A : Estimates} {J : Graph} {x f : Tape}
    {H : ActualDegrees → ActualDegrees} {y m : Tape → Tape}
    {T : Tape → Tape → Tape} {W : Family} {P : Set (Tape × Tape)}
    {c : List Bool} {a : ℕ}
    (cl : IsClosed J) (b : ActualTuringLe (base J) x) (g : ActualTuringLe A.code x)
    (swap : SwapRandomness) (complete : CompleteMinima x)
    (sections : ∀ R, ∃ w, Least (sectionAt J x R) w ∧
      MartinLofRelative (join (x,R)) w ∧ T (split R).1 w = m R)
    (eq : ∀ R, actualDegree (y R) = actualDegree (join (x,R)))
    (adjoin : ∀ᵐ R ∂fairHaar,
      H (actualDegree (join (x,R))) = actualDegree (join (f,R)))
    (mp : MeasurableSet P)
    (choice : ∀ R, ∃ u, H (actualDegree (y R)) = actualDegree u ∧ (R,u) ∈ P)
    (inner : ∀ R u, (R,u) ∈ P → innerSuccess c a m W R u)
    (laws : Laws A c T W x) (dom : ActualTuringLe x f) :
    ActualTuringLe (jumpTape x) f ∧
      ∃ z i p l, Least (unionAt J x) z ∧ MartinLofRelative x z ∧
        A.candidates (stripIndex l p) x (observation p c i a f) = {z} ∧
        ClosedOver (join (x,f)) {z} ∧ ActualTuringLe z (join (x,f)) := by
  obtain ⟨z,i,p,l,u,r,mass,attains⟩ :=
    select_and_read cl b swap (fun R => T (split R).1) m sections H y eq adjoin mp choice
  obtain ⟨k,inside⟩ := laws.interior z r
  have success := observed_success mass attains inner
  obtain ⟨bound,hit⟩ := positive_observations (V := seenEvent f i a) (W := row W T z)
    (T := fun t => T t z) fairHaar_fair split_continuous.fst.measurable
    (laws.measurable z r) ((conditioned_ac p).ae_le (laws.regular z r))
    (fun n => (nested_open i a f n).measurableSet) (laws.rows z r)
    (fun n _ => (nested_open i a f n).preimage (continuous_const.prodMk continuous_id)) success
  let O := observation p c i a f
  let B := stripIndex k p
  let good (n j : ℕ) := j.unpair.1 = n ∧ Matches (fun t => T t z) (tableAt j.unpair.2)
  have upper (j : ℕ) : O j ≤ A.score B j (x,z) + 2/100 := by
    refine (bound j.unpair.1 (tableAt j.unpair.2)).trans (add_le_add_left ?_ _)
    simpa only [Nat.pair_unpair,B] using laws.lower k p z (inside p) j.unpair.1 j.unpair.2
  have high (n : ℕ) : ∃ j, good n j ∧ 9/10 < O j := by
    obtain ⟨q,hq,h⟩ := hit n
    obtain ⟨d,rfl⟩ := tableAt_surjective q
    exact ⟨Nat.pair n d,by simpa only [good,O,observation,Nat.unpair_pair,true_and] using And.intro hq h⟩
  have low (w) (hw : w ∈ A.strip B) (ne : w ≠ z) :
      ∃ n, ∀ j, good n j → A.score B j (x,w) < 1/10 := by
    obtain ⟨n,h⟩ := laws.separate k p z r (inside p) w hw ne
    refine ⟨n,fun j hj => ?_⟩
    have v := h j.unpair.2 hj.2
    rw [← hj.1,Nat.pair_unpair] at v
    exact v
  have unique := A.singleton (inside p) upper good high low
  have obs := observation_trace p c i a f
  have closed : ClosedOver (join (x,f)) (A.candidates B x O) :=
    A.effectively_closed g obs
  rw [unique] at closed
  exact ⟨A.jump_of_observations g obs dom (complete _ _ l u r) (inside p) upper good high low,
    z,i,p,k,l,r,unique,closed,A.compute g obs unique⟩

end FirstJump.Recovery

import FirstJump.Recovery
import FirstJump.Coding
import FirstJump.Scalar
import FirstJump.Ordinary

/-! Connect the actual coding and scalar providers to §6. -/
open Set MeasureTheory Filter
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.MissingMass
  (split join join_split split_continuous split_measurePreserving)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open FirstJump.Attainment FirstJump.Observations
noncomputable section
namespace FirstJump.Recovery
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

/-- Output of the selection step, with W the trimmed event. The chosen
point y is the *input*. Its output is only existentially quantified. -/
structure Selection (H : ActualDegrees → ActualDegrees) where
  y : Tape → Tape
  m : Tape → Tape
  K : Set (Tape × Tape)
  W : Family
  P : Set (Tape × Tape)
  a : ℕ
  c : List Bool
  closed : IsClosed K
  minimal : ∀ v, Least (Prod.mk v ⁻¹' K) (m v)
  high : RR.Cone (fun v => actualDegree (y v) = actualDegree v ∧ MartinLofRelative v (m v))
  predicate : MeasurableSet P
  choice : ∀ v, ∃ u, H (actualDegree (y v)) = actualDegree u ∧ (v,u) ∈ P
  inner : ∀ v u, (v,u) ∈ P → innerSuccess c a m W v u
  event : ∀ n, MeasurableSet {p : (Tape × Tape) × Tape × Tape |
    p.2.2 ∈ W n p.1.1 p.1.2 p.2.1}

variable {H : ActualDegrees → ActualDegrees}
namespace Selection
variable (D : Selection H) (S : Coding.Schedule)

def graph : Graph := {p | p.2.2 ∈ Scalar.pullback (split p.2.1).1
  (Prod.mk (Coding.v S p.1 p.2.1) ⁻¹' D.K)}

theorem closed_graph : IsClosed (D.graph S) := by
  have h := Scalar.closed_pullback_family (X := Tape × Tape)
    (K := fun v => Prod.mk (Coding.v S v.1 v.2) ⁻¹' D.K)
    (r := fun v => (split v.2).1) (split_continuous.fst.comp continuous_snd)
    (D.closed.preimage (((Coding.continuous_v S).comp continuous_fst).prodMk continuous_snd))
  exact h.preimage ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)

def rows (x : Tape) : Family := fun n R => D.W n (Coding.v S x R)

theorem measurable_rows (x z : Tape) (n : ℕ) :
    MeasurableSet (row (D.rows S x) Scalar.T z n) := by
  have v : Measurable (fun p : (Tape × Tape) × Tape => Coding.v S x p.1.1) :=
    (Coding.continuous_v S).measurable.comp (measurable_const.prodMk measurable_fst.fst)
  have t : Measurable (fun p : (Tape × Tape) × Tape => Scalar.T (split p.1.1).1 z) :=
    (Scalar.measurable_T_left z).comp (split_continuous.fst.measurable.comp measurable_fst.fst)
  exact (D.event n).preimage ((v.prodMk measurable_fst.snd).prodMk (t.prodMk measurable_snd))

theorem sections (x : Tape) (rand : ∀ R, MartinLofRelative (Coding.v S x R) (D.m (Coding.v S x R))) :
    ∀ R, ∃ w, Least (sectionAt (D.graph S) x R) w ∧
      MartinLofRelative (join (x,R)) w ∧ Scalar.T (split R).1 w = D.m (Coding.v S x R) := by
  intro R
  have hr : ActualTuringLe (split R).1 R := by
    have q := (join_projects (split R).1 (split R).2).1
    rw [show join ((split R).1,(split R).2) = R from join_split R] at q
    exact q
  have m : MartinLofRelative (join (x,R)) (D.m (Coding.v S x R)) :=
    fun g b => rand R g (recursive_oracle_mono (Coding.join_le_v S x R) b)
  have k := D.minimal (Coding.v S x R)
  obtain ⟨_,z,h,l,_,r,_,v,_⟩ := Scalar.compact_random_minimum
    (hr.trans (join_projects x R).2) m
    (D.closed.preimage (continuous_const.prodMk continuous_id)) k.1 k.2
  exact ⟨z,⟨h,l⟩,r,v⟩
end Selection

theorem regular {x z : Tape} (m : MartinLofRelative x z) :
    ∀ᵐ R ∂fairHaar, ContinuousAt (fun t => Scalar.T t z) (split R).1 := by
  obtain ⟨l,k,h⟩ := Scalar.exists_strip (Scalar.random_irrational m)
  have p : MeasurePreserving Prod.fst (fairHaar.prod fairHaar) fairHaar :=
    measurePreserving_fst
  have u := (p.comp split_measurePreserving).quasiMeasurePreserving.ae
    (Scalar.ae_continuousAt_T (Scalar.strip_interior k h))
  exact u.mono fun _ v => v.comp (f := fun t : Tape => (t,z)) (continuousAt_id.prodMk continuousAt_const)

/-- The two §5 estimates required from the limit at the coding schedule.
An n here is the zero-based test index, i.e. written level n+1. -/
structure Limits (D : Selection H) (S : Coding.Schedule) where
  value : ℕ → List Bool → ℕ → Selector → Tape × Tape → ℝ
  cont : ∀ l, 3 ≤ l → ∀ p n q, ContinuousOn (value l p n q) (Prod.snd ⁻¹' Scalar.strip l)
  lower : ∀ l, 3 ≤ l → ∀ p n q x w, w ∈ Scalar.strip l →
    estimated (conditioned p) (conditioned D.c) fairHaar (fun R => (split R).1)
      (row (D.rows S x) Scalar.T w n) q ≤ value l p n q (x,w)
  separate : ∀ l, 3 ≤ l → ∀ p x w z, w ∈ Scalar.strip l → z ∈ Scalar.strip l →
    Scalar.val w ≠ Scalar.val z → ∃ n, ∀ q : Selector,
      (∀ᵐ r ∂fairHaar, q.read r = none ∨ q.read r = some (bits q.k (Scalar.T r z))) →
      value l p n q (x,w) < 1/10

namespace Limits
variable {D : Selection H} {S : Coding.Schedule} (L : Limits D S)

def prefixAt (i : ℕ) : List Bool := (Encodable.decode i.unpair.2 : Option (List Bool)).getD []

theorem prefixAt_eq (l : ℕ) (p : List Bool) : prefixAt (stripIndex l p) = p := by
  simp [prefixAt,stripIndex]

def estimates : Estimates where
  strip i := Scalar.strip (max 3 i.unpair.1)
  closed _ := Scalar.strip_closed _
  score i j := L.value (max 3 i.unpair.1) (prefixAt i) j.unpair.1 (tableAt j.unpair.2)
  cont _ _ := L.cont _ (le_max_left _ _) _ _ _
  nonneg i j x w h := by
    apply le_trans _ (L.lower _ (le_max_left _ _) _ _ _ _ _ h)
    apply integral_nonneg
    intro R
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => measureReal_nonneg)

theorem laws (x : Tape) : Laws L.estimates D.c Scalar.T (D.rows S x) x where
  interior z r := by
    obtain ⟨l,k,m⟩ := Scalar.exists_strip (Scalar.random_irrational r)
    exact ⟨l,fun p => by simpa only [estimates,stripIndex,Nat.unpair_pair,max_eq_right k] using m⟩
  measurable z _ := Scalar.measurable_T_left z
  regular _ r := regular r
  rows z _ := D.measurable_rows S x z
  lower l p z h n d := by
    simp only [estimates,Nat.unpair_pair,prefixAt_eq]
    exact L.lower _ (le_max_left _ _) p n (tableAt d) x z h
  separate l p z r h w v ne := by
    have u : Scalar.val w ≠ Scalar.val z :=
      fun e => ne (Scalar.expansion_unique (Scalar.random_irrational r) e)
    obtain ⟨n,g⟩ := L.separate _ (le_max_left _ _) p x w z v h u
    refine ⟨n,fun d m => ?_⟩
    simp only [estimates,Nat.unpair_pair,prefixAt_eq]
    exact g _ (Eventually.of_forall m)
end Limits

def Adjoins (H : ActualDegrees → ActualDegrees) : Prop :=
  RR.Cone (fun x => ∀ f, H (actualDegree x) = actualDegree f →
    ∀ᵐ R ∂fairHaar, H (actualDegree (join (x,R))) = actualDegree (join (f,R)))

/-- Instantiate §6 with the actual coding map and scalar transformation.
The one cone base includes the graph codes and the *whole* family of
continuous estimates. No choice of level, table or opposing point is
needed to form that base. -/
theorem jump_cone (D : Selection H) (S : Coding.Schedule) (L : Limits D S)
    (swap : SwapRandomness) (complete : ∀ x, CompleteMinima x)
    (adjoin : Adjoins H) (dom : RR.Cone (RR.At H ActualTuringLe)) :
    RR.Cone (RR.At H AboveJump) := by
  obtain ⟨b,hb⟩ := D.high
  obtain ⟨d,hd⟩ := Coding.degree S
  obtain ⟨c,hc⟩ := RR.Cone.inter dom adjoin
  let U := join (base (D.graph S),L.estimates.code)
  refine ⟨join (join (b,d),join (c,U)),fun x h => ?_⟩
  have bd := ActualTuringLe.trans (join_projects _ _).1 h
  have cu := ActualTuringLe.trans (join_projects _ _).2 h
  have bx := ActualTuringLe.trans (join_projects _ _).1 bd
  have dx := ActualTuringLe.trans (join_projects _ _).2 bd
  have ux := ActualTuringLe.trans (join_projects _ _).2 cu
  obtain ⟨⟨f,e,fx⟩,a⟩ := hc x (ActualTuringLe.trans (join_projects _ _).1 cu)
  let v := Coding.v S x
  have hi (R : Tape) := hb (v R)
    ((bx.trans (join_projects x R).1).trans (Coding.join_le_v S x R))
  let P : Set (Tape × Tape) := {p | (v p.1,p.2) ∈ D.P}
  have mp : MeasurableSet P := D.predicate.preimage
    (((Coding.continuous_v S).comp (continuous_const.prodMk continuous_fst)).prodMk
      continuous_snd).measurable
  have k := recover (H := H) (a := D.a) (y := D.y ∘ v) (m := D.m ∘ v)
    (D.closed_graph S) (ActualTuringLe.trans (join_projects _ _).1 ux)
    (ActualTuringLe.trans (join_projects _ _).2 ux) swap (complete x)
    (D.sections S x fun R => (hi R).2)
    (fun R => (hi R).1.trans (hd x dx R)) (a f e) mp
    (fun R => D.choice (v R)) (fun R u hu => D.inner (v R) u hu) (L.laws x) fx
  exact ⟨f,e,k.1⟩
end FirstJump.Recovery

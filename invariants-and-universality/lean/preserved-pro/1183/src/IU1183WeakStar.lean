module
public import MeasureGeometry
public import Mathlib.Order.PrimeSeparator
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Order.Disjointed
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
set_option linter.unusedSectionVars false

open MeasureTheory Set Function Filter Topology TopologicalSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
class ProbabilityAlgebra (M : Type*) [CompleteBooleanAlgebra M] [MetricSpace M] where
  mass : M → ℝ
  mass_bot : mass ⊥ = 0
  mass_top : mass ⊤ = 1
  strictMono : StrictMono mass
  modular : ∀ a b, mass (a ⊔ b) + mass (a ⊓ b) = mass a + mass b
  dist_eq : ∀ a b, dist a b = mass ((a \ b) ⊔ (b \ a))
  approx : ∀ (s : Set M) (ε : ℝ), 0 < ε → ∃ t : Finset M, ↑t ⊆ s ∧ mass (sSup s) < mass (t.sup id) + ε
export ProbabilityAlgebra (mass)
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
end

@[expose] public section
set_option linter.unusedSectionVars false

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped symmDiff ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open ProbabilityAlgebra
variable {M : Type*} [CompleteBooleanAlgebra M] [MetricSpace M] [ProbabilityAlgebra M]
variable {Ω : Type*} {A B : ConcreteSetAlgebra Ω} {I : Type*}

theorem mass_mono : Monotone (mass : M → ℝ) :=
  (ProbabilityAlgebra.strictMono (M := M)).monotone

theorem mass_nn (a : M) : 0 ≤ mass a := by
  rw [← mass_bot (M := M)]
  exact mass_mono bot_le

theorem mass_sub (a b : M) : mass a - mass b ≤ dist a b := by
  rw [dist_eq]
  have h := mass_mono (le_symmDiff_sup_right a b)
  have r := modular (a ∆ b) b
  change mass a - mass b ≤ mass (a ∆ b)
  linarith [mass_nn ((a ∆ b) ⊓ b)]

theorem continuous_mass : Continuous (mass : M → ℝ) := by
  apply LipschitzWith.continuous (K := 1)
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  have h := mass_sub b a
  rw [dist_comm] at h
  exact ⟨by linarith, mass_sub a b⟩

theorem dist_comp (a b : M) : dist aᶜ bᶜ = dist a b := by
  rw [dist_eq, dist_eq]
  exact congrArg mass (compl_symmDiff_compl a b)

theorem cont_comp {X : Type*} [TopologicalSpace X] {f : X → M}
    (hf : Continuous f) : Continuous (fun x => (f x)ᶜ) :=
  (Isometry.continuous (isometry_iff_dist_eq.mpr (dist_comp (M := M)) :
    Isometry (fun a : M => aᶜ))).comp hf

theorem dist_cap (b a c : M) : dist (b ⊓ a) (b ⊓ c) ≤ dist a c := by
  rw [dist_eq, dist_eq]
  apply mass_mono
  exact (inf_symmDiff_distrib_left b a c).symm.le.trans inf_le_right

theorem cont_cap {X : Type*} [TopologicalSpace X] {f g : X → M}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x ⊓ g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp (hf.tendsto x) _ (half_pos he),
    Metric.tendsto_nhds.mp (hg.tendsto x) _ (half_pos he)] with y hy hz
  have h := dist_cap (g x) (f y) (f x)
  rw [inf_comm (g x), inf_comm (g x)] at h
  exact (dist_triangle _ (f y ⊓ g x) _).trans_lt (by
    linarith [dist_cap (f y) (g y) (g x)])

theorem cont_cup {X : Type*} [TopologicalSpace X] {f g : X → M}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x ⊔ g x) := by
  simpa only [compl_inf, compl_compl] using cont_comp (cont_cap (cont_comp hf) (cont_comp hg))

def evCompl (E : B.Event) : B.Event := ⟨E.1ᶜ, B.compl_mem E.2⟩

def evUnion (E F : B.Event) : B.Event := ⟨E.1 ∪ F.1, B.union_mem E.2 F.2⟩

def evInter (E F : B.Event) : B.Event := ⟨E.1 ∩ F.1, B.inter_mem E.2 F.2⟩

def evBase (h : A.events ⊆ B.events) (U : A.Event) : B.Event := ⟨U.1,h U.2⟩

def evDelta (E F : B.Event) : B.Event :=
  evUnion (evInter E (evCompl F)) (evInter F (evCompl E))

structure BooleanReadout (u : B.Event → M) : Prop where
  empty : u ⟨∅,B.empty_mem⟩ = ⊥
  compl : ∀ E, u (evCompl E) = (u E)ᶜ
  union : ∀ E F, u (evUnion E F) = u E ⊔ u F

namespace BooleanReadout
variable {u : B.Event → M} (hu : BooleanReadout u)
include hu
omit [MetricSpace M] [ProbabilityAlgebra M] in
theorem inter (E F : B.Event) : u (evInter E F) = u E ⊓ u F := by
  have e : evInter E F = evCompl (evUnion (evCompl E) (evCompl F)) :=
    Subtype.ext (by change E.1 ∩ F.1 = (E.1ᶜ ∪ F.1ᶜ)ᶜ; simp)
  rw [e, hu.compl, hu.union, hu.compl, hu.compl, compl_sup, compl_compl, compl_compl]

omit [MetricSpace M] [ProbabilityAlgebra M] in
theorem delta (E F : B.Event) : u (evDelta E F) = u E ∆ u F := by
  rw [evDelta, hu.union, hu.inter, hu.inter, hu.compl, hu.compl, symmDiff_eq]

omit [MetricSpace M] [ProbabilityAlgebra M] in
theorem mono {E F : B.Event} (h : E.1 ⊆ F.1) : u E ≤ u F :=
  sup_eq_right.mp ((hu.union E F).symm.trans (congrArg u (Subtype.ext (union_eq_self_of_subset_left h))))

def charge : FinitePositiveEventCharge B where
  value E := ENNReal.ofReal (mass (u E))
  empty := by rw [hu.empty, mass_bot, ENNReal.ofReal_zero]
  finite_univ := ENNReal.ofReal_ne_top
  add_disjoint := by
    intro E F h
    have hd : evInter E F = ⟨∅,B.empty_mem⟩ := Subtype.ext (Set.disjoint_iff_inter_eq_empty.mp h)
    have e := modular (u E) (u F)
    rw [← hu.inter, hd, hu.empty, mass_bot, add_zero] at e
    change ENNReal.ofReal (mass (u (evUnion E F))) = _
    rw [hu.union, e, ENNReal.ofReal_add (mass_nn _) (mass_nn _)]

theorem real_charge (E : B.Event) : (hu.charge.value E).toReal = mass (u E) :=
  ENNReal.toReal_ofReal (mass_nn _)
end BooleanReadout

def paste (a : M) (u v : I → M) : I → M := fun i => a ⊓ u i ⊔ aᶜ ⊓ v i
def Stable (K : Set (I → M)) : Prop := ∀ a, ∀ u ∈ K, ∀ v ∈ K, paste a u v ∈ K
def disagreement (u v : I → M) := ⨆ i, (u i ∆ v i)
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
end

@[expose] public section
set_option linter.unusedSectionVars false

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped symmDiff ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open ProbabilityAlgebra
variable {M : Type*} [CompleteBooleanAlgebra M] [MetricSpace M] [ProbabilityAlgebra M]
variable {Ω : Type*} {A B : ConcreteSetAlgebra Ω} {I : Type*}

def eventTV (ρ σ : FinitePositiveEventCharge B) : ℝ :=
  sSup (range fun E => |(ρ.value E).toReal - (σ.value E).toReal|)

variable {u v : B.Event → M}
private def pairs (u v : B.Event → M) : Set (M × M) := range (fun E => (u E,v E))

private theorem cap_mem (hu : BooleanReadout u) (hv : BooleanReadout v)
    {p q : M × M} (hp : p ∈ closure (pairs u v)) (hq : q ∈ closure (pairs u v)) :
    (p.1 ⊓ q.1,p.2 ⊓ q.2) ∈ closure (pairs u v) := by
  refine map_mem_closure₂ (f := fun x y : M × M => (x.1 ⊓ y.1,x.2 ⊓ y.2))
    ((cont_cap continuous_fst.fst continuous_snd.fst).prodMk
      (cont_cap continuous_fst.snd continuous_snd.snd)) hp hq ?_
  rintro _ ⟨E,rfl⟩ _ ⟨F,rfl⟩
  exact ⟨evInter E F, Prod.ext (hu.inter E F) (hv.inter E F)⟩

private theorem cup_mem (hu : BooleanReadout u) (hv : BooleanReadout v)
    {p q : M × M} (hp : p ∈ closure (pairs u v)) (hq : q ∈ closure (pairs u v)) :
    (p.1 ⊔ q.1,p.2 ⊔ q.2) ∈ closure (pairs u v) := by
  refine map_mem_closure₂ (f := fun x y : M × M => (x.1 ⊔ y.1,x.2 ⊔ y.2))
    ((cont_cup continuous_fst.fst continuous_snd.fst).prodMk
      (cont_cup continuous_fst.snd continuous_snd.snd)) hp hq ?_
  rintro _ ⟨E,rfl⟩ _ ⟨F,rfl⟩
  exact ⟨evUnion E F, Prod.ext (hu.union E F) (hv.union E F)⟩

private theorem capture (hu : BooleanReadout u) (hv : BooleanReadout v)
    (diag : ∀ a : M, (a,a) ∈ closure (pairs u v)) (E : B.Event) :
    (u E ∆ v E, (⊥ : M)) ∈ closure (pairs u v) := by
  have one (F : B.Event) : (u F ⊓ (v F)ᶜ, (⊥ : M)) ∈ closure (pairs u v) := by
    have k : (u F,v F) ∈ closure (pairs u v) := subset_closure ⟨F,rfl⟩
    simpa only [inf_compl_eq_bot] using cap_mem hu hv k (diag (v F)ᶜ)
  have h := cup_mem hu hv (one E) (one (evCompl E))
  simpa only [hu.compl, hv.compl, compl_compl, symmDiff_eq, bot_sup_eq, inf_comm (u E)ᶜ] using h

private theorem capture_join (hu : BooleanReadout u) (hv : BooleanReadout v)
    (diag : ∀ a : M, (a,a) ∈ closure (pairs u v))
    (t : Finset M) (ht : ↑t ⊆ range fun E => u E ∆ v E) :
    (t.sup id, (⊥ : M)) ∈ closure (pairs u v) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact diag ⊥
  | @insert x t _ ih =>
    obtain ⟨E,rfl⟩ := ht (Finset.mem_insert_self x t)
    have k := ih (fun z hz => ht (Finset.mem_insert_of_mem hz))
    simpa only [Finset.sup_insert, id_eq, bot_sup_eq] using
      cup_mem hu hv (capture hu hv diag E) k

theorem variation_lub (hu : BooleanReadout u) (hv : BooleanReadout v)
    {f : A.Event → M} (hd : DenseRange f) (h : A.events ⊆ B.events)
    (h₁ : ∀ U, u (evBase h U) = f U) (h₂ : ∀ U, v (evBase h U) = f U) :
    IsLUB (range fun E => |(hu.charge.value E).toReal - (hv.charge.value E).toReal|)
      (mass (disagreement u v)) := by
  have diag (a : M) : (a,a) ∈ closure (pairs u v) := by
    refine map_mem_closure (f := fun x : M => (x,x))
      (continuous_id.prodMk continuous_id) (hd a) ?_
    rintro _ ⟨U,rfl⟩
    exact ⟨evBase h U, Prod.ext (h₁ U) (h₂ U)⟩
  constructor
  · rintro _ ⟨E,rfl⟩
    dsimp only
    rw [hu.real_charge, hv.real_charge]
    have e : |mass (u E) - mass (v E)| ≤ dist (u E) (v E) := by
      have h₃ := mass_sub (v E) (u E)
      rw [dist_comm] at h₃
      exact abs_le.mpr ⟨by linarith, mass_sub _ _⟩
    apply e.trans
    rw [dist_eq]
    exact mass_mono (le_iSup (fun F => u F ∆ v F) E)
  · intro b hb
    have hel : closure (pairs u v) ⊆ {p : M × M | mass p.1 - mass p.2 ≤ b} := by
      apply closure_minimal _ (isClosed_le ((continuous_mass.comp continuous_fst).sub
        (continuous_mass.comp continuous_snd)) continuous_const)
      rintro _ ⟨E,rfl⟩
      have e := hb (mem_range_self E)
      rw [hu.real_charge, hv.real_charge] at e
      exact (le_abs_self _).trans e
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨t,ht,e⟩ := approx (range fun E => u E ∆ v E) ε hε
    have hcap : mass (t.sup id) - mass (⊥ : M) ≤ b := hel (capture_join hu hv diag t ht)
    rw [mass_bot, sub_zero] at hcap
    rw [disagreement, ← sSup_range]
    exact e.le.trans (add_le_add_left hcap _)

theorem variation_eq (hu : BooleanReadout u) (hv : BooleanReadout v)
    {f : A.Event → M} (hd : DenseRange f) (h : A.events ⊆ B.events)
    (h₁ : ∀ U, u (evBase h U) = f U) (h₂ : ∀ U, v (evBase h U) = f U) :
    eventTV hu.charge hv.charge = mass (disagreement u v) := by
  have : Nonempty B.Event := ⟨⟨∅, B.empty_mem⟩⟩
  exact (variation_lub hu hv hd h h₁ h₂).csSup_eq (range_nonempty _)
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
end

@[expose] public section
set_option linter.unusedSectionVars false

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped symmDiff ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open ProbabilityAlgebra
variable {M : Type*} [CompleteBooleanAlgebra M] [MetricSpace M] [ProbabilityAlgebra M]
variable {Ω : Type*} {A B : ConcreteSetAlgebra Ω} {I : Type*}

section Cut
variable {L : Type*} [BooleanAlgebra L] {b x y x' y' : L}
def Agree (b x y : L) : Prop := b ⊓ x = b ⊓ y

theorem Agree.symm (h : Agree b x y) : Agree b y x := Eq.symm h

theorem Agree.trans (h : Agree b x y) (k : Agree b y x') : Agree b x x' := Eq.trans h k

theorem Agree.cup (h : Agree b x y) (k : Agree b x' y') : Agree b (x ⊔ x') (y ⊔ y') := by
  unfold Agree at *
  rw [inf_sup_left, inf_sup_left, h, k]

theorem Agree.neg (h : Agree b x y) : Agree b xᶜ yᶜ := by
  have e (z : L) : b ⊓ (b ⊓ z)ᶜ = b ⊓ zᶜ := by
    rw [compl_inf, inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
  exact (e x).symm.trans ((congrArg (fun t => b ⊓ tᶜ) h).trans (e y))

theorem Agree.join (h : Agree b x y) (k : Agree bᶜ x y) : x = y := by
  have e (z : L) : b ⊓ z ⊔ bᶜ ⊓ z = z := by rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
  exact (e x).symm.trans ((congrArg₂ (· ⊔ ·) h k).trans (e y))

theorem Agree.mono {a : L} (h : Agree b x y) (ha : a ≤ b) : Agree a x y := by
  unfold Agree at *
  rw [← inf_eq_left.mpr ha, inf_assoc, h, ← inf_assoc]

theorem agree_left (a : M) (u v : I → M) (i : I) : Agree a (paste a u v i) (u i) := by
  rw [Agree, paste, inf_sup_left, ← inf_assoc, ← inf_assoc, inf_idem, inf_compl_eq_bot,
    bot_inf_eq, sup_bot_eq]

theorem agree_right (a : M) (u v : I → M) (i : I) : Agree aᶜ (paste a u v i) (v i) := by
  rw [Agree, paste, inf_sup_left, ← inf_assoc, ← inf_assoc, inf_idem, compl_inf_self,
    bot_inf_eq, bot_sup_eq]

end Cut

def readouts (h : A.events ⊆ B.events) (f : A.Event → M) : Set (B.Event → M) :=
  {u | BooleanReadout u ∧ ∀ U, u (evBase h U) = f U}

theorem stable_readouts (h : A.events ⊆ B.events) (f : A.Event → M) :
    Stable (readouts h f) := by
  rintro a u ⟨hu,eu⟩ v ⟨hv,ev⟩
  have l := agree_left a u v
  have r := agree_right a u v
  refine ⟨⟨?_, fun E => ?_, fun E F => ?_⟩, fun U => ?_⟩
  · exact Agree.join (b := a) (by rw [← hu.empty]; exact l _) (by rw [← hv.empty]; exact r _)
  · apply Agree.join (b := a)
    · exact (l _).trans (by rw [hu.compl]; exact (l E).neg.symm)
    · exact (r _).trans (by rw [hv.compl]; exact (r E).neg.symm)
  · apply Agree.join (b := a)
    · exact (l _).trans (by rw [hu.union]; exact ((l E).cup (l F)).symm)
    · exact (r _).trans (by rw [hv.union]; exact ((r E).cup (r F)).symm)
  · exact (l _).join (by rw [eu U, ← ev U]; exact r _) |>.trans (eu U)

theorem closed_readouts (h : A.events ⊆ B.events) (f : A.Event → M) :
    IsClosed (readouts h f) := by
  have e : readouts h f =
      {u : B.Event → M | u ⟨∅,B.empty_mem⟩ = ⊥} ∩
      (⋂ E, {u | u (evCompl E) = (u E)ᶜ}) ∩
      (⋂ E, ⋂ F, {u | u (evUnion E F) = u E ⊔ u F}) ∩
      (⋂ U, {u | u (evBase h U) = f U}) := by
    ext u
    simp only [readouts, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun ⟨g,t⟩ => ⟨⟨⟨g.empty,g.compl⟩,g.union⟩,t⟩,
      fun ⟨⟨⟨d,c⟩,b⟩,t⟩ => ⟨⟨d,c,b⟩,t⟩⟩
  rw [e]
  have c (E : B.Event) : Continuous (fun u : B.Event → M => u E) := continuous_apply E
  exact (((isClosed_eq (c _) continuous_const).inter
    (isClosed_iInter fun _ => isClosed_eq (c _) (cont_comp (c _)))).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (c _) (cont_cup (c _) (c _)))).inter
    (isClosed_iInter fun _ => isClosed_eq (c _) continuous_const)
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
end

@[expose] public section
set_option linter.unusedSectionVars false

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped symmDiff ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open ProbabilityAlgebra
variable {M : Type*} [CompleteBooleanAlgebra M] [MetricSpace M] [ProbabilityAlgebra M]
variable {Ω : Type*} {A B : ConcreteSetAlgebra Ω} {I : Type*}

/-- The region where two assignments have the same binary pattern on s. -/
def matchOn (s : Finset I) (v u : I → M) : M :=
  (s.sup fun i => v i ∆ u i)ᶜ

theorem le_matchOn {s : Finset I} {v u : I → M} {b : M} :
    b ≤ matchOn s v u ↔ ∀ i ∈ s, Agree b (v i) (u i) := by
  have h (x y : M) : b ≤ (x ∆ y)ᶜ ↔ Agree b x y := by
    rw [le_compl_iff_disjoint_right,disjoint_iff,inf_symmDiff_distrib_left,symmDiff_eq_bot]
    rfl
  rw [matchOn, le_compl_comm, Finset.sup_le_iff]
  exact forall_congr' fun i => forall_congr' fun _ => le_compl_comm.trans (h _ _)

theorem match_paste (s : Finset I) (v u w : I → M) :
    matchOn s v u ⊔ matchOn s v w ≤ matchOn s v (paste (matchOn s v u) u w) := by
  let a := matchOn s v u
  let b := matchOn s v w
  have hu : ∀ i ∈ s, Agree a (v i) (u i) := le_matchOn.mp le_rfl
  have hw : ∀ i ∈ s, Agree b (v i) (w i) := le_matchOn.mp le_rfl
  have ha : a ≤ matchOn s v (paste a u w) :=
    le_matchOn.mpr fun i hi => (hu i hi).trans (agree_left a u w i).symm
  have hb : b ⊓ aᶜ ≤ matchOn s v (paste a u w) :=
    le_matchOn.mpr fun i hi => ((hw i hi).mono inf_le_left).trans
      ((agree_right a u w i).symm.mono inf_le_right)
  refine sup_le ha ?_
  exact (sup_inf_inf_compl (x := b) (y := a)).symm.le.trans (sup_le (inf_le_right.trans ha) hb)

theorem finite_matches {K : Set (I → M)} (hne : K.Nonempty) (hp : Stable K)
    (s : Finset I) (v : I → M) (t : Finset M)
    (ht : ↑t ⊆ range fun u : K => matchOn s v u.1) :
    ∃ w ∈ K, t.sup id ≤ matchOn s v w := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨hne.choose,hne.choose_spec,by simp⟩
  | @insert a t _ ih =>
    obtain ⟨u,rfl⟩ := ht (Finset.mem_insert_self a t)
    obtain ⟨w,hw,h⟩ := ih (fun i hi => ht (Finset.mem_insert_of_mem hi))
    refine ⟨_,hp (matchOn s v u.1) u.1 u.2 w hw,?_⟩
    rw [Finset.sup_insert,id_eq]
    exact (sup_le_sup le_rfl h).trans (match_paste s v u.1 w)

theorem match_approx {K : Set (I → M)} (hne : K.Nonempty) (hp : Stable K)
    (s : Finset I) (v : I → M) (hm : (⨆ u : K, matchOn s v u.1) = ⊤)
    (ε : ℝ) (he : 0 < ε) : ∃ w ∈ K, ∀ i ∈ s, dist (v i) (w i) < ε := by
  obtain ⟨t,ht,h⟩ := approx (range fun u : K => matchOn s v u.1) ε he
  rw [sSup_range,hm,mass_top] at h
  obtain ⟨w,hw,hw'⟩ := finite_matches hne hp s v t ht
  refine ⟨w,hw,fun i hi => ?_⟩
  let d := s.sup fun j => v j ∆ w j
  have hm' := mass_mono hw'
  change mass (t.sup id) ≤ mass dᶜ at hm'
  have e := modular d dᶜ
  rw [inf_compl_eq_bot,sup_compl_eq_top,mass_top,mass_bot] at e
  rw [dist_eq]
  have hh : v i ∆ w i ≤ d := Finset.le_sup (f := fun j => v j ∆ w j) hi
  exact (mass_mono hh).trans_lt (by linarith)

theorem match_closed {K : Set (I → M)} (hne : K.Nonempty) (hp : Stable K)
    (hc : IsClosed K) (v : I → M) (hm : ∀ s : Finset I, (⨆ u : K, matchOn s v u.1) = ⊤) :
    v ∈ K := by
  classical
  rw [← hc.closure_eq,mem_closure_iff]
  intro V hV hv
  have hv' := hV.mem_nhds hv
  rw [nhds_pi, Filter.mem_pi, exists_finite_iff_finset] at hv'
  obtain ⟨s,T,hT,ht⟩ := hv'
  choose r hr hsub using fun i => Metric.mem_nhds_iff.mp (hT i)
  by_cases hs : s.Nonempty
  · let ε := s.inf' hs r
    have he : 0 < ε := (Finset.lt_inf'_iff hs).mpr fun i _ => hr i
    obtain ⟨w,hw,h⟩ := match_approx hne hp s v (hm s) ε he
    refine ⟨w,ht (fun i hi => hsub i ?_),hw⟩
    rw [Metric.mem_ball,dist_comm]
    exact (h i hi).trans_le (Finset.inf'_le r hi)
  · obtain ⟨w,hw⟩ := hne
    exact ⟨w,ht (fun i hi => (hs ⟨i,hi⟩).elim),hw⟩
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
end

@[expose] public section
set_option linter.unusedSectionVars false

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped symmDiff ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open ProbabilityAlgebra
variable {M : Type*} [CompleteBooleanAlgebra M] [MetricSpace M] [ProbabilityAlgebra M]
variable {Ω : Type*} {A B : ConcreteSetAlgebra Ω} {I : Type*}

namespace Representation
open Order
abbrev Spec (L : Type*) [BooleanAlgebra L] := {J : Ideal L // J.IsPrime}
section Stone
variable {L : Type*} [BooleanAlgebra L]

def hat (x : L) : Set (Spec L) := {J | x ∉ J.1}

theorem hat_bot : hat (⊥ : L) = ∅ := by
  ext J
  simp [hat, Ideal.bot_mem]

theorem hat_sup (x y : L) : hat (x ⊔ y) = hat x ∪ hat y := by
  ext J
  simp only [hat,mem_ofPred_eq,mem_union,Ideal.sup_mem_iff]
  tauto

theorem hat_compl (x : L) : hat xᶜ = (hat x)ᶜ := by
  ext J
  simp only [hat,mem_ofPred_eq,mem_compl_iff,not_not]
  exact ⟨fun h => J.2.mem_or_compl_mem.resolve_right h,
    fun hx h => J.2.toIsProper.notMem_of_compl_mem h hx⟩

theorem hat_mono {x y : L} (h : x ≤ y) : hat x ⊆ hat y :=
  fun J hx hy => hx (J.1.lower h hy)

theorem hat_le {x y : L} (h : hat x ⊆ hat y) : x ≤ y := by
  by_contra hn
  have hd : Disjoint (PFilter.principal x : Set L) (Ideal.principal y : Set L) :=
    Set.disjoint_left.mpr fun _ ha hb => hn ((PFilter.mem_principal.mp ha).trans
      (Ideal.mem_principal.mp hb))
  obtain ⟨J,hJ,hle,hdis⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  have hx : (⟨J,hJ⟩ : Spec L) ∈ hat x :=
    Set.disjoint_left.mp hdis (PFilter.mem_principal.mpr le_rfl)
  exact h hx (hle (Ideal.mem_principal.mpr le_rfl))

end Stone

inductive Term (I M : Type*) where
  | const (a : M)
  | coord (i : I)
  | neg (t : Term I M)
  | cup (s t : Term I M)

namespace Term
def eval (x : I → M) : Term I M → M
  | const a => a
  | coord i => x i
  | neg t => (eval x t)ᶜ
  | cup s t => eval x s ⊔ eval x t

theorem cont (t : Term I M) : Continuous fun x => eval x t := by
  induction t with
  | const => exact continuous_const
  | coord i => exact continuous_apply i
  | neg t ih => exact cont_comp ih
  | cup s t hs ht => exact cont_cup hs ht

theorem respects (t : Term I M) {u v : I → M} {a : M} (h : ∀ i, Agree a (u i) (v i)) :
    Agree a (eval u t) (eval v t) := by
  induction t with
  | const => exact Eq.refl _
  | coord i => exact h i
  | neg t ih => exact ih.neg
  | cup s t hs ht => exact hs.cup ht

def cap (s t : Term I M) := neg (cup (neg s) (neg t))

theorem eval_cap (u : I → M) (s t : Term I M) : eval u (cap s t) = eval u s ⊓ eval u t := by
  simp only [cap,eval,compl_sup,compl_compl]

theorem matching (s : Finset I) (v : I → M) :
    ∃ t : Term I M, ∀ u, eval u t = matchOn s v u := by
  classical
  suffices ∃ t : Term I M, ∀ u : I → M, eval u t = (s.sup fun i => v i ∆ u i) by
    obtain ⟨t,ht⟩ := this
    exact ⟨neg t,fun u => by rw [eval,ht,matchOn]⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨const ⊥,fun u => by rw [eval, Finset.sup_empty]⟩
  | @insert i s _ ih =>
    obtain ⟨t,ht⟩ := ih
    let p : Term I M := const (v i)
    let q : Term I M := coord i
    refine ⟨cup (cup (cap p (neg q)) (cap q (neg p))) t, fun u => ?_⟩
    rw [eval,eval,eval_cap,eval_cap,ht,Finset.sup_insert,symmDiff_eq]
    rfl
end Term

variable (K : Set (I → M))
abbrev Carrier := K × Spec M
def code (t : Term I M) : Set (Carrier K) := {p | p.2 ∈ hat (t.eval p.1.1)}

theorem code_bot : code K (.const ⊥) = ∅ := by
  ext p
  simp [code, Term.eval, hat_bot]

theorem code_neg (t : Term I M) : code K (.neg t) = (code K t)ᶜ := by
  ext p
  simp only [code,mem_ofPred_eq,Term.eval,hat_compl,mem_compl_iff]

theorem code_cup (s t : Term I M) : code K (.cup s t) = code K s ∪ code K t := by
  ext p
  simp only [code,mem_ofPred_eq,Term.eval,hat_sup,mem_union]

theorem code_eq {s t : Term I M} (e : code K s = code K t) (x : K) :
    s.eval x.1 = t.eval x.1 := by
  have h : hat (s.eval x.1) = hat (t.eval x.1) := by
    ext J
    exact Set.ext_iff.mp e (x,J)
  exact le_antisymm (hat_le h.le) (hat_le h.ge)

def total : ConcreteSetAlgebra (Carrier K) where
  events := range (code K)
  empty_mem := ⟨_,code_bot K⟩
  compl_mem := by rintro _ ⟨t,rfl⟩; exact ⟨_,code_neg K t⟩
  union_mem := by rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩; exact ⟨_,code_cup K s t⟩

def base : ConcreteSetAlgebra (Carrier K) where
  events := range (fun a => code K (.const a))
  empty_mem := ⟨_,code_bot K⟩
  compl_mem := by
    rintro _ ⟨a,rfl⟩
    exact ⟨aᶜ,code_neg K (.const a)⟩
  union_mem := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a ⊔ b,code_cup K (.const a) (.const b)⟩

theorem inclusion : (base K).events ⊆ (total K).events := by
  rintro _ ⟨a,rfl⟩
  exact ⟨.const a,rfl⟩

def event (t : Term I M) : (total K).Event := ⟨code K t,t,rfl⟩
def constant (a : M) : (base K).Event := ⟨code K (.const a),a,rfl⟩
theorem event_surj : Surjective (event K) := by
  rintro ⟨_,t,rfl⟩
  exact ⟨t,rfl⟩
theorem constant_surj : Surjective (constant K) := by
  rintro ⟨_,a,rfl⟩
  exact ⟨a,rfl⟩

theorem event_neg (t : Term I M) : event K (.neg t) = evCompl (event K t) :=
  Subtype.ext (code_neg K t)

theorem event_cup (s t : Term I M) : event K (.cup s t) = evUnion (event K s) (event K t) :=
  Subtype.ext (code_cup K s t)

def evaluate (x : K) (E : (total K).Event) : M :=
  ((event_surj K E).choose).eval x.1

theorem evaluate_event (x : K) (t : Term I M) :
    evaluate K x (event K t) = t.eval x.1 :=
  code_eq K (congrArg Subtype.val (event_surj K (event K t)).choose_spec) x

theorem evaluate_boolean (x : K) : BooleanReadout (evaluate K x) := by
  constructor
  · rw [show (⟨∅,_⟩ : (total K).Event) = event K (.const ⊥) from
      Subtype.ext (code_bot K).symm, evaluate_event]
    rfl
  · intro E
    obtain ⟨t,rfl⟩ := event_surj K E
    rw [← event_neg, evaluate_event, evaluate_event]
    rfl
  · intro E F
    obtain ⟨s,rfl⟩ := event_surj K E
    obtain ⟨t,rfl⟩ := event_surj K F
    rw [← event_cup, evaluate_event, evaluate_event, evaluate_event]
    rfl

def baseValue (x : K) := evaluate K x ∘ evBase (inclusion K)

theorem base_const (x : K) (a : M) : baseValue K x (constant K a) = a :=
  evaluate_event K x (.const a)

theorem base_surj (x : K) : Surjective (baseValue K x) := fun a => ⟨_,base_const K x a⟩

theorem base_boolean (x : K) : BooleanReadout (baseValue K x) :=
  ⟨(evaluate_boolean K x).empty,fun E => (evaluate_boolean K x).compl (evBase (inclusion K) E),
   fun E F => (evaluate_boolean K x).union (evBase (inclusion K) E) (evBase (inclusion K) F)⟩

abbrev models (x : K) := readouts (inclusion K) (baseValue K x)

def model (x y : K) : models K x := by
  refine ⟨evaluate K y,evaluate_boolean K y,fun U => ?_⟩
  obtain ⟨a,rfl⟩ := constant_surj K U
  exact (base_const K y a).trans (base_const K x a).symm

def coords {x : K} (g : models K x) (i : I) := g.1 (event K (.coord i))

theorem model_coords (x y : K) : coords K (model K x y) = y.1 :=
  funext fun i => evaluate_event K y (.coord i)

theorem model_term {x : K} (g : models K x) (t : Term I M) :
    g.1 (event K t) = t.eval (coords K g) := by
  induction t with
  | const a => exact (g.2.2 (constant K a)).trans (base_const K x a)
  | coord => rfl
  | neg t ih => rw [event_neg,g.2.1.compl,ih]; rfl
  | cup s t hs ht => rw [event_cup,g.2.1.union,hs,ht]; rfl

theorem coords_mem (hc : IsClosed K) (hp : Stable K) {x : K} (g : models K x) :
    coords K g ∈ K := by
  refine match_closed ⟨_,x.2⟩ hp hc _ (fun s => ?_)
  let b := ⨆ u : K, matchOn s (coords K g) u.1
  obtain ⟨t,ht⟩ := Term.matching s (coords K g)
  have le : (event K t).1 ⊆ (event K (.const b)).1 := by
    intro p h
    have hle : t.eval p.1.1 ≤ b := (ht p.1.1).le.trans
      (le_iSup (fun u : K => matchOn s (coords K g) u.1) p.1)
    exact hat_mono hle h
  have hg := g.2.1.mono le
  rw [model_term,model_term,ht,Term.eval] at hg
  exact top_unique ((le_matchOn.mpr (fun _ _ => Eq.refl _)).trans hg)

def evaluateHomeomorph (hc : IsClosed K) (hp : Stable K) (x : K) : K ≃ₜ models K x := by
  let back : models K x → K := fun g => ⟨coords K g,coords_mem K hc hp g⟩
  refine ⟨⟨model K x,back,fun y => Subtype.ext (model_coords K x y),?_⟩,?_,?_⟩
  · intro g
    apply Subtype.ext
    funext E
    obtain ⟨t,rfl⟩ := event_surj K E
    exact (evaluate_event K (back g) t).trans (model_term K g t).symm
  · apply continuous_induced_rng.mpr
    apply continuous_pi
    intro E
    obtain ⟨t,rfl⟩ := event_surj K E
    exact (t.cont.comp continuous_subtype_val).congr fun y => (evaluate_event K y t).symm
  · apply continuous_induced_rng.mpr
    exact continuous_pi fun i => (continuous_apply (event K (.coord i))).comp continuous_subtype_val

theorem model_disagreement (x y z : K) :
    disagreement (model K x y).1 (model K x z).1 = disagreement y.1 z.1 := by
  apply le_antisymm
  · apply iSup_le
    intro E
    obtain ⟨t,rfl⟩ := event_surj K E
    change evaluate K y (event K t) ∆ evaluate K z (event K t) ≤ _
    rw [evaluate_event,evaluate_event]
    let b := disagreement y.1 z.1
    have a : ∀ i, Agree bᶜ (y.1 i) (z.1 i) := by
      intro i
      rw [Agree, ← symmDiff_eq_bot, ← inf_symmDiff_distrib_left, ← disjoint_iff,
        disjoint_compl_left_iff]
      exact le_iSup (fun j => y.1 j ∆ z.1 j) i
    rw [← disjoint_compl_left_iff,disjoint_iff,inf_symmDiff_distrib_left,symmDiff_eq_bot]
    exact t.respects a
  · apply iSup_le
    intro i
    have h := le_iSup (fun E => evaluate K y E ∆ evaluate K z E) (event K (.coord i))
    rw [evaluate_event,evaluate_event] at h
    exact h

end Representation
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
end

@[expose] public section
set_option linter.unusedSectionVars false

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped symmDiff ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open ProbabilityAlgebra
variable {M : Type*} [CompleteBooleanAlgebra M] [MetricSpace M] [ProbabilityAlgebra M]
variable {Ω : Type*} {A B : ConcreteSetAlgebra Ω} {I : Type*}

variable {N : Type*} [CompleteBooleanAlgebra N] [MetricSpace N] [ProbabilityAlgebra N]
variable {f : A.Event → M} {g : A.Event → N}

theorem BooleanReadout.top (hf : BooleanReadout f) : f ⟨univ,A.univ_mem⟩ = ⊤ := by
  rw [show (⟨univ,A.univ_mem⟩ : A.Event) = evCompl ⟨∅,A.empty_mem⟩ from
    Subtype.ext compl_empty.symm,hf.compl,hf.empty,compl_bot]

theorem BooleanReadout.probability (hf : BooleanReadout f) :
    hf.charge.value ⟨univ,A.univ_mem⟩ = 1 := by
  change ENNReal.ofReal (mass (f ⟨univ,A.univ_mem⟩)) = 1
  rw [hf.top,mass_top,ENNReal.ofReal_one]

theorem identifyBase [CompleteSpace M] (hf : BooleanReadout f) (hg : BooleanReadout g)
    (sf : Surjective f) (dg : DenseRange g) (eqm : ∀ E, mass (f E) = mass (g E)) :
    ∃ e : M ≃o N, (∀ E, e (f E) = g E) ∧ ∀ a, mass (e a) = mass a := by
  classical
  let j := surjInv sf
  have hj (a) : f (j a) = a := surjInv_eq sf a
  have d (E F) : dist (g E) (g F) = dist (f E) (f F) := by
    have h := eqm (evDelta E F)
    rw [hg.delta,hf.delta] at h
    rw [dist_eq,dist_eq]
    exact h.symm
  let k := g ∘ j
  have hk (E) : k (f E) = g E := by
    change g (j (f E)) = g E
    exact dist_eq_zero.mp (by rw [d,hj,dist_self])
  have iso : Isometry k := by
    apply isometry_iff_dist_eq.mpr
    intro a b
    change dist (g (j a)) (g (j b)) = _
    rw [d,hj,hj]
  have sk : Surjective k := by
    intro y
    have h : closure (range g) ⊆ range k :=
      closure_minimal (by rintro _ ⟨E,rfl⟩; exact ⟨f E,hk E⟩) iso.isClosedEmbedding.isClosed_range
    exact h (dg y)
  have cup (a b : M) : k (a ⊔ b) = k a ⊔ k b := by
    obtain ⟨E,rfl⟩ := sf a
    obtain ⟨F,rfl⟩ := sf b
    rw [← hf.union,hk,hk,hk,hg.union]
  let e : M ≃o N := {
    toEquiv := Equiv.ofBijective k ⟨iso.injective,sk⟩
    map_rel_iff' := by
      intro a b
      change k a ≤ k b ↔ a ≤ b
      rw [← sup_eq_right, ← cup,iso.injective.eq_iff,sup_eq_right] }
  exact ⟨e,hk,fun a => (eqm (j a)).symm.trans (congrArg mass (hj a))⟩

theorem transferReadout (e : M ≃o N) (he : ∀ E, e (f E) = g E)
    (hm : ∀ a, mass (e a) = mass a) {h : A.events ⊆ B.events}
    {u : B.Event → N} (hu : BooleanReadout u) (eu : ∀ E, u (evBase h E) = g E) :
    ∃ v : B.Event → M, BooleanReadout v ∧ (∀ E, v (evBase h E) = f E) ∧
      ∀ E, mass (u E) = mass (v E) := by
  refine ⟨fun E => e.symm (u E), ⟨?_,?_,?_⟩,?_,?_⟩
  · rw [hu.empty,e.symm.map_bot]
  · intro E
    rw [hu.compl,map_compl']
  · intro E F
    rw [hu.union,e.symm.map_sup]
  · intro E
    dsimp only
    rw [eu, ← he, e.symm_apply_apply]
  · intro E
    exact (congrArg mass (e.apply_symm_apply _)).symm.trans (hm _)
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
end

@[expose] public section
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal symmDiff
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open EventMeasureAlgebra
noncomputable section
set_option maxHeartbeats 700000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def eventMass (a : EventMeasureAlgebra μ) : ℝ := a.1.real univ

theorem eventMass_ofSet (μ : Measure X) {s : Set X} (hs : MeasurableSet s) :
    eventMass (ofSet μ hs) = μ.real s := by
  change ((μ.restrict s) univ).toReal = (μ s).toReal
  rw [Measure.restrict_apply_univ]

theorem event_ofRep (a : EventMeasureAlgebra μ) : ofSet μ (rep_measurable a) = a :=
  Subtype.ext (rep_restrict a).symm

theorem event_ofSet_exists (a : EventMeasureAlgebra μ) :
    ∃ s : Set X, ∃ hs : MeasurableSet s, a = ofSet μ hs :=
  ⟨rep a,rep_measurable a,(event_ofRep a).symm⟩

variable [IsFiniteMeasure μ]

theorem eventMass_strictMono (μ : Measure X) [IsFiniteMeasure μ] :
    StrictMono (eventMass (μ := μ)) := by
  intro a b h
  have ha : IsFiniteMeasure a.1 := by rw [rep_restrict a]; infer_instance
  have hb : IsFiniteMeasure b.1 := by rw [rep_restrict b]; infer_instance
  have lt : a.1 univ < b.1 univ := by
    have hl : a.1 ≤ b.1 := h.le
    exact lt_of_le_of_ne (hl univ) (fun e => h.ne (Subtype.ext (Measure.eq_of_le_of_measure_univ_eq hl e)))
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr lt

theorem eventMass_modular (a b : EventMeasureAlgebra μ) :
    eventMass (a ⊔ b) + eventMass (a ⊓ b) = eventMass a + eventMass b := by
  obtain ⟨s,hs,rfl⟩ := event_ofSet_exists a
  obtain ⟨t,ht,rfl⟩ := event_ofSet_exists b
  rw [ofSet_sup,ofSet_inf,eventMass_ofSet,eventMass_ofSet,eventMass_ofSet,eventMass_ofSet]
  exact measureReal_union_add_inter ht

theorem event_ofSet_sdiff (μ : Measure X) [IsFiniteMeasure μ] {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ofSet μ hs \ ofSet μ ht = ofSet μ (hs.diff ht) := by
  rw [_root_.sdiff_eq]
  change ofSet μ hs ⊓ notEvent μ (ofSet μ ht) = _
  rw [notEvent_ofSet]
  exact ofSet_inf μ hs ht.compl

theorem eventMass_delta_ofSet (μ : Measure X) [IsFiniteMeasure μ] {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    eventMass ((ofSet μ hs \ ofSet μ ht) ⊔ (ofSet μ ht \ ofSet μ hs)) = μ.real (s ∆ t) := by
  rw [event_ofSet_sdiff,event_ofSet_sdiff,ofSet_sup,eventMass_ofSet]
  rfl

/-- Symmetric-difference metric on the original event restrictions. -/
instance eventMetric (μ : Measure X) [IsFiniteMeasure μ] : MetricSpace (EventMeasureAlgebra μ) where
  dist a b := eventMass ((a \ b) ⊔ (b \ a))
  dist_self a := by
    obtain ⟨s,hs,rfl⟩ := event_ofSet_exists a
    rw [eventMass_delta_ofSet]
    simp
  dist_comm a b := congrArg eventMass (sup_comm _ _)
  dist_triangle a b c := by
    obtain ⟨s,hs,rfl⟩ := event_ofSet_exists a
    obtain ⟨t,ht,rfl⟩ := event_ofSet_exists b
    obtain ⟨v,hv,rfl⟩ := event_ofSet_exists c
    rw [eventMass_delta_ofSet,eventMass_delta_ofSet,eventMass_delta_ofSet]
    exact measureReal_symmDiff_le _
  eq_of_dist_eq_zero := by
    intro a b h
    obtain ⟨s,hs,rfl⟩ := event_ofSet_exists a
    obtain ⟨t,ht,rfl⟩ := event_ofSet_exists b
    change eventMass ((ofSet μ hs \ ofSet μ ht) ⊔ (ofSet μ ht \ ofSet μ hs)) = 0 at h
    rw [eventMass_delta_ofSet,measureReal_eq_zero_iff,measure_symmDiff_eq_zero_iff] at h
    exact (ofSet_eq_iff μ hs ht).mpr h

theorem event_dist_ofSet (μ : Measure X) [IsFiniteMeasure μ] {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    dist (ofSet μ hs) (ofSet μ ht) = μ.real (s ∆ t) :=
  eventMass_delta_ofSet μ hs ht

theorem eventMass_approx (s : Set (EventMeasureAlgebra μ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : Finset (EventMeasureAlgebra μ), ↑t ⊆ s ∧
      eventMass (sSup s) < eventMass (t.sup id) + ε := by
  classical
  let A (i : s) := rep i.1
  have hA (i : s) : MeasurableSet (A i) := rep_measurable i.1
  obtain ⟨J,hJ,hcover⟩ := finiteMeasure_countable_essential_cover μ A hA
  let : Countable J := hJ.to_subtype
  let U := ⋃ j : J, A j.1
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun j : J => hA j.1)
  have hsup : sSup s ≤ ofSet μ hU := by
    apply sSup_le
    intro a ha
    let i : s := ⟨a,ha⟩
    change a.1 ≤ μ.restrict U
    rw [rep_restrict a]
    apply Measure.restrict_mono_ae
    change ∀ᵐ x ∂μ, x ∈ A i → x ∈ U
    rw [ae_iff]
    have he : {x | ¬ (x ∈ A i → x ∈ U)} = A i \ U := by
      ext x
      change (¬ (x ∈ A i → x ∈ U)) ↔ (x ∈ A i ∧ x ∉ U)
      simp
    rw [he]
    exact hcover i
  let V (t : Finset J) := ⋃ j ∈ t, A j.1
  have hm : Monotone V := fun _ _ h => iUnion₂_mono' fun j hj => ⟨j,h hj,Subset.rfl⟩
  have he : ⋃ t, V t = U := by
    apply Subset.antisymm
    · exact iUnion_subset fun t => iUnion₂_subset fun j _ => subset_iUnion (fun j : J => A j.1) j
    · apply iUnion_subset
      intro j
      exact subset_iUnion_of_subset ({j} : Finset J)
        (subset_iUnion₂_of_subset j (Finset.mem_singleton_self j) Subset.rfl)
  have ht : Tendsto (fun t => μ.real (V t)) atTop (𝓝 (μ.real U)) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) hm
    rw [he] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top μ U)).comp h
  obtain ⟨t,hlt⟩ := (ht.eventually (lt_mem_nhds (sub_lt_self (μ.real U) hε))).exists
  let f (j : J) := j.1.1
  have hV : MeasurableSet (V t) := t.measurableSet_biUnion fun j _ => hA j.1
  have hv : ofSet μ hV = (t.image f).sup id := by
    have eq (b : Finset J) (hb : MeasurableSet (V b)) :
        ofSet μ hb = (b.image f).sup id := by
      induction b using Finset.induction_on with
      | empty =>
        have hv0 : V ∅ = ∅ := by simp [V]
        rw [Finset.image_empty,Finset.sup_empty,← ofSet_bot μ]
        exact Subtype.ext (congrArg (fun q => μ.restrict q) hv0)
      | @insert j b _ ih =>
        have hbb : MeasurableSet (V b) := b.measurableSet_biUnion fun i _ => hA i.1
        rw [Finset.image_insert,Finset.sup_insert,id_eq,← ih hbb]
        have hj : f j = ofSet μ (hA j.1) := (event_ofRep j.1.1).symm
        rw [hj,ofSet_sup]
        exact Subtype.ext (congrArg (fun q => μ.restrict q)
          (show V (insert j b) = A j.1 ∪ V b from Finset.set_biUnion_insert j b (fun k : J => A k.1)))
    exact eq t hV
  refine ⟨t.image f,?_,?_⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact j.1.2
  · rw [← hv,eventMass_ofSet]
    have h := (eventMass_strictMono μ).monotone hsup
    rw [eventMass_ofSet] at h
    exact h.trans_lt (sub_lt_iff_lt_add.mp hlt)

#print axioms eventMetric
#print axioms eventMass_approx
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

@[expose] public section
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal symmDiff
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open EventMeasureAlgebra
noncomputable section
set_option maxHeartbeats 700000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem eventMass_bot (μ : Measure X) [IsFiniteMeasure μ] :
    eventMass (⊥ : EventMeasureAlgebra μ) = 0 := by
  rw [← ofSet_bot μ,eventMass_ofSet]
  simp

/-- The completed base algebra is the original lattice of event restrictions. -/
instance eventProbability (μ : Measure X) [IsProbabilityMeasure μ] :
    ProbabilityAlgebra (EventMeasureAlgebra μ) where
  mass := eventMass
  mass_bot := eventMass_bot μ
  mass_top := by rw [← ofSet_top μ,eventMass_ofSet]; simp
  strictMono := eventMass_strictMono μ
  modular := eventMass_modular
  dist_eq _ _ := rfl
  approx := eventMass_approx

theorem mass_ofSet (μ : Measure X) [IsProbabilityMeasure μ] {s : Set X} (hs : MeasurableSet s) :
    mass (ofSet μ hs) = μ.real s := eventMass_ofSet μ hs

/-- Representatives with no successive change from time n on agree with the liminf. -/
private theorem liminf_bound (A : ℕ → Set X) (n : ℕ) :
    A n ∆ (⋃ j : ℕ, ⋂ k : ℕ, A (k + j)) ⊆
      ⋃ k : ℕ, A (k + n) ∆ A (k + n + 1) := by
  intro x hx
  by_contra hn
  have he (k : ℕ) : x ∈ A (k + n) ↔ x ∈ A n := by
    induction k with
    | zero => rw [zero_add]
    | succ k ih =>
      rw [Nat.succ_add]
      have hne : x ∉ A (k + n) ∆ A (k + n + 1) :=
        fun h => hn (mem_iUnion.mpr ⟨k,h⟩)
      exact Iff.trans ⟨fun h => Classical.byContradiction fun h' => hne (Or.inr ⟨h,h'⟩),
        fun h => Classical.byContradiction fun h' => hne (Or.inl ⟨h,h'⟩)⟩ ih
  rcases hx with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact h₂ (mem_iUnion.mpr ⟨n,mem_iInter.mpr fun k => (he k).mpr h₁⟩)
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h₁
    exact h₂ ((he j).mp (by rw [add_comm]; exact mem_iInter.mp hj n))

/-- Completeness in the symmetric-difference metric, without a countable generation hypothesis. -/
instance eventCompleteSpace (μ : Measure X) [IsFiniteMeasure μ] :
    CompleteSpace (EventMeasureAlgebra μ) := by
  refine Metric.complete_of_convergent_controlled_sequences
    (fun n => (1/2 : ℝ) ^ n) (fun _ => by positivity) ?_
  intro u hu
  let A (n : ℕ) := rep (u n)
  let L := ⋃ j : ℕ, ⋂ k : ℕ, A (k + j)
  have hL : MeasurableSet L := MeasurableSet.iUnion fun j =>
    MeasurableSet.iInter fun k => rep_measurable (u (k + j))
  refine ⟨ofSet μ hL,?_⟩
  let B (k : ℕ) := ENNReal.ofReal ((1/2 : ℝ) ^ k)
  have hsum : Summable (fun k : ℕ => (1/2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hlim := ENNReal.tendsto_sum_nat_add B hsum.tsum_ofReal_ne_top
  have hstep (k : ℕ) : μ (A k ∆ A (k + 1)) ≤ B k := by
    have h := hu k k (k+1) le_rfl (Nat.le_succ _)
    have hd : dist (u k) (u (k+1)) = μ.real (A k ∆ A (k + 1)) := by
      simpa only [event_ofRep] using
        event_dist_ofSet μ (rep_measurable (u k)) (rep_measurable (u (k+1)))
    rw [hd] at h
    exact le_trans (le_of_eq (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm)
      (ENNReal.ofReal_le_ofReal h.le)
  have hzero : Tendsto (fun n => μ (A n ∆ L)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) (fun n => ?_)
    exact le_trans (measure_mono (liminf_bound A n))
      ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => hstep (k+n)))
  rw [tendsto_iff_dist_tendsto_zero]
  have hd (n : ℕ) : dist (u n) (ofSet μ hL) = (μ (A n ∆ L)).toReal := by
    simpa only [event_ofRep,Measure.real] using event_dist_ofSet μ (rep_measurable (u n)) hL
  simp_rw [hd]
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hzero

/-- A point mass would define an indivisible positive event. -/
theorem nullSingletonClass_of_event_denselyOrdered (μ : Measure X)
    [IsFiniteMeasure μ] [MeasurableSingletonClass X]
    (h : DenselyOrdered (EventMeasureAlgebra μ)) : NullSingletonClass μ := by
  constructor
  intro x
  by_contra hp
  have hsx := measurableSet_singleton x
  have hu : ⊥ < ofSet μ hsx := by
    apply bot_lt_iff_ne_bot.mpr
    intro he
    have hz := congrArg eventMass he
    rw [eventMass_ofSet,eventMass_bot,measureReal_eq_zero_iff] at hz
    exact hp hz
  obtain ⟨w,hw,hwu⟩ := h.dense _ _ hu
  obtain ⟨s,hs,rfl⟩ := event_ofSet_exists w
  have he := inf_eq_left.mpr hwu.le
  rw [ofSet_inf] at he
  by_cases hx : x ∈ s
  · have hh : s ∩ {x} = {x} := inter_eq_right.mpr (singleton_subset_iff.mpr hx)
    exact hwu.ne (he.symm.trans (Subtype.ext (congrArg (fun q => μ.restrict q) hh)))
  · have hh : s ∩ {x} = ∅ := by
      ext z
      simp only [Set.mem_inter_iff,mem_singleton_iff,mem_empty_iff_false,iff_false]
      rintro ⟨hz,rfl⟩
      exact hx hz
    exact hw.ne' (he.symm.trans ((show ofSet μ (hs.inter hsx) = ofSet μ MeasurableSet.empty
      from Subtype.ext (congrArg (fun q => μ.restrict q) hh)).trans (ofSet_bot μ)))

section Stone
variable [TopologicalSpace X] [OpensMeasurableSpace X]

def clopenEvent (μ : Measure X) (C : Clopens X) : EventMeasureAlgebra μ :=
  ofSet μ C.isOpen.measurableSet

theorem mass_clopenEvent (μ : Measure X) [IsProbabilityMeasure μ] (C : Clopens X) :
    mass (clopenEvent μ C) = μ.real (C : Set X) :=
  mass_ofSet μ C.isOpen.measurableSet

theorem clopenEvent_dense [T2Space X] (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (hB : IsTopologicalBasis {A : Set X | IsClopen A}) : DenseRange (clopenEvent μ) := by
  rw [Metric.denseRange_iff]
  intro a ε hε
  obtain ⟨s,hs,rfl⟩ := event_ofSet_exists a
  have hδ := half_pos hε
  have hp := (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨K,hKs,hK,hmK⟩ := hs.exists_isCompact_sdiff_lt (measure_ne_top μ s) hp
  obtain ⟨U,hsU,hU,_,hmU⟩ := hs.exists_isOpen_sdiff_lt (measure_ne_top μ s) hp
  obtain ⟨D,hKD,hDU⟩ := compact_has_clopen_neighborhood hK hU (hKs.trans hsU) hB
  refine ⟨D,?_⟩
  unfold clopenEvent
  rw [event_dist_ofSet, measureReal_symmDiff_eq hs D.isOpen.measurableSet]
  have bound {T : Set X} (hT : μ T < ENNReal.ofReal (ε / 2)) : μ.real T < ε / 2 := by
    simpa only [Measure.real,ENNReal.toReal_ofReal hδ.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top μ T) ENNReal.ofReal_ne_top).mpr hT
  exact lt_of_lt_of_eq (add_lt_add
    (bound ((measure_mono (sdiff_subset_sdiff Subset.rfl hKD)).trans_lt hmK))
    (bound ((measure_mono (sdiff_subset_sdiff hDU Subset.rfl)).trans_lt hmU))) (add_halves ε)

/-- Arbitrarily fine finite clopen partitions, with every cell nonempty. -/
def SmallClopenPartitions (μ : Measure X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (W : Fin n → Clopens X),
    (∀ i, W i ≠ ⊥ ∧ μ.real (W i : Set X) < ε) ∧
    (∀ x, ∃ i, x ∈ W i) ∧ Pairwise (fun i j => Disjoint (W i) (W j))

omit [OpensMeasurableSpace X] in
theorem smallClopenPartitions_iff [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [μ.OuterRegular] (hB : IsTopologicalBasis {A : Set X | IsClopen A}) :
    SmallClopenPartitions μ ↔ NullSingletonClass μ := by
  classical
  constructor
  · intro h
    constructor
    intro x
    by_contra hx
    have hd := (ENNReal.toReal_pos hx (measure_ne_top μ _))
    obtain ⟨n,W,hm,hU,_⟩ := h (μ.real {x}) hd
    obtain ⟨i,hi⟩ := hU x
    exact (hm i).2.not_ge (measureReal_mono (singleton_subset_iff.mpr hi))
  intro h ε hp
  have hD (x : X) : ∃ D : Clopens X, x ∈ D ∧ μ.real (D : Set X) < ε := by
    have h : μ ({x} : Set X) < ENNReal.ofReal ε := by
      rw [measure_singleton]; exact ENNReal.ofReal_pos.mpr hp
    rw [compactRadon_measure_eq_clopen_outer μ isCompact_singleton hB] at h
    obtain ⟨D,hD⟩ := iInf_lt_iff.mp h
    obtain ⟨hx,hxD⟩ := iInf_lt_iff.mp hD
    refine ⟨D,hx (mem_singleton x),?_⟩
    simpa only [Measure.real,ENNReal.toReal_ofReal hp.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hxD
  choose D hDx hDm using hD
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (D x : Set X)) (fun x => (D x).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,hDx x⟩)
  let V (x : F) := D x.1
  obtain ⟨W,hWV,hWe,hWd⟩ := Fintype.exists_disjointed_le V
  have hc : (⋃ i, (W i : Set X)) = ⋃ i, (V i : Set X) := by
    simpa only [Clopens.coe_finset_sup,Finset.mem_univ,iUnion_true] using
      congrArg (fun q : Clopens X => (q : Set X)) hWe
  let t := Finset.univ.filter (fun i => W i ≠ ⊥)
  let f (k : Fin t.card) := (t.equivFin.symm k).1
  refine ⟨t.card,fun i => W (f i),fun i => ⟨?_,?_⟩,fun x => ?_,?_⟩
  · exact (Finset.mem_filter.mp (t.equivFin.symm i).2).2
  · exact (measureReal_mono (show (W (f i) : Set X) ⊆ D (f i).1 from hWV _)).trans_lt (hDm _)
  · obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
    have hxW : x ∈ ⋃ i, (W i : Set X) := by
      rw [hc]
      exact mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxW
    have hne : W i ≠ ⊥ := by
      intro he
      rw [he] at hi
      exact hi
    let a : t := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩⟩
    exact ⟨t.equivFin a,by simp only [f, Equiv.symm_apply_apply]; exact hi⟩
  · exact hWd.comp_of_injective (Subtype.val_injective.comp t.equivFin.symm.injective)

theorem event_denselyOrdered [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [μ.OuterRegular] [NullSingletonClass μ] (hB : IsTopologicalBasis {A : Set X | IsClopen A}) :
    DenselyOrdered (EventMeasureAlgebra μ) := by
  classical
  constructor
  intro a b hab
  let d := b \ a
  have hd : ⊥ < d := bot_lt_iff_ne_bot.mpr fun he => hab.not_ge (sdiff_eq_bot_iff.mp he)
  have hp := eventMass_strictMono μ hd
  rw [eventMass_bot] at hp
  obtain ⟨n,D,hDm,hDx,_⟩ :=
    (smallClopenPartitions_iff μ hB).mpr (by infer_instance) (eventMass d) hp
  have hp' : 0 < μ.real (rep d) := by rw [← eventMass_ofSet μ (rep_measurable d),event_ofRep]; exact hp
  have hw : ∃ x, 0 < μ.real (rep d ∩ (D x : Set X)) := by
    by_contra! he
    have hs : rep d ⊆ ⋃ x ∈ (Finset.univ : Finset (Fin n)), rep d ∩ (D x : Set X) := by
      intro y hy
      obtain ⟨x,hyx⟩ := hDx y
      exact mem_iUnion₂.mpr ⟨x,Finset.mem_univ _,hy,hyx⟩
    exact hp'.not_ge ((measureReal_mono hs (measure_ne_top μ _)).trans
      ((measureReal_biUnion_finset_le Finset.univ (fun x => rep d ∩ (D x : Set X))).trans (Finset.sum_nonpos (fun x _ => he x))))
  obtain ⟨x,hx⟩ := hw
  let w := d ⊓ clopenEvent μ (D x)
  have hwpos : 0 < eventMass w := by
    have h := eventMass_ofSet μ ((rep_measurable d).inter (D x).isOpen.measurableSet)
    rw [← ofSet_inf μ (rep_measurable d) (D x).isOpen.measurableSet, event_ofRep] at h
    exact hx.trans_eq h.symm
  have hwlt : eventMass w < eventMass d :=
    ((eventMass_strictMono μ).monotone inf_le_right).trans_lt
      ((eventMass_ofSet μ (D x).isOpen.measurableSet).trans_lt (hDm x).2)
  have hl : w ≤ b ∧ Disjoint w a := le_sdiff.mp (show w ≤ d from inf_le_left)
  refine ⟨a ⊔ w,lt_of_le_not_ge le_sup_left (fun h => ?_),
    lt_of_le_not_ge (sup_le hab.le hl.1) (fun h => ?_)⟩
  · have he : w = ⊥ := hl.2.eq_bot_of_le (le_sup_right.trans h)
    rw [he,eventMass_bot] at hwpos
    exact lt_irrefl _ hwpos
  · exact hwlt.not_ge ((eventMass_strictMono μ).monotone (sdiff_le_iff.mpr h))

theorem event_denselyOrdered_iff [T2Space X] [CompactSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [μ.OuterRegular]
    (hB : IsTopologicalBasis {A : Set X | IsClopen A}) :
    DenselyOrdered (EventMeasureAlgebra μ) ↔ NullSingletonClass μ :=
  ⟨nullSingletonClass_of_event_denselyOrdered μ, fun _ => event_denselyOrdered μ hB⟩
end Stone

#print axioms eventProbability
#print axioms eventCompleteSpace
#print axioms clopenEvent_dense
#print axioms smallClopenPartitions_iff
#print axioms event_denselyOrdered_iff
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

@[expose] public section
set_option linter.unusedSectionVars false


open MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal symmDiff
open InvariantsAndUniversality.MeasureExtensions

namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183

set_option maxHeartbeats 420000
variable {Ω : Type*} {A B : ConcreteSetAlgebra Ω}

/-- The actual event of disagreement with a base event. -/
def chargeDiff (h : A.events ⊆ B.events) (E : B.Event) (U : A.Event) : B.Event :=
  ⟨E.1 ∆ U.1, B.union_mem (B.inter_mem E.2 (B.compl_mem (h U.2)))
    (B.inter_mem (h U.2) (B.compl_mem E.2))⟩

/-- Midpoint extremality among all positive charge extensions on the given algebra. -/
def ChargeExtreme (m : FinitePositiveEventCharge A) (h : A.events ⊆ B.events)
    (ρ : FinitePositiveEventCharge B) : Prop :=
  RawChargeExtends m h ρ ∧
  ∀ σ τ : FinitePositiveEventCharge B, RawChargeExtends m h σ → RawChargeExtends m h τ →
    (∀ E : B.Event, σ.value E + τ.value E = ρ.value E + ρ.value E) → σ = ρ ∧ τ = ρ

/-- Every event can be approximated in the extension by actual base events. -/
def ChargeDeterministic (m : FinitePositiveEventCharge A) (h : A.events ⊆ B.events)
    (ρ : FinitePositiveEventCharge B) : Prop :=
  RawChargeExtends m h ρ ∧
  ∀ E : B.Event, ∀ ε : ℝ, 0 < ε → ∃ U : A.Event, (ρ.value (chargeDiff h E U)).toReal < ε

local instance stoneBorel (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) :=
  borel _
local instance stoneBorelSpace (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) :=
  ⟨rfl⟩

noncomputable abbrev stoneLaw (m : FinitePositiveEventCharge A) :
    Measure (RawStoneSpace A) := (rawChargeRadon m).1

private theorem charge_eq_of_stoneLaw_eq {m n : FinitePositiveEventCharge A}
    (he : stoneLaw m = stoneLaw n) : m = n := by
  apply FinitePositiveEventCharge.ext_value
  intro E
  exact (rawChargeRadon_hat m E).symm.trans
    ((congrArg (fun μ : Measure (RawStoneSpace A) => μ (rawStoneHat A E)) he).trans
      (rawChargeRadon_hat n E))

private theorem stoneLaw_midpoint {σ τ ρ : FinitePositiveEventCharge B}
    (he : ∀ E : B.Event, σ.value E + τ.value E = ρ.value E + ρ.value E) :
    stoneLaw σ + stoneLaw τ = stoneLaw ρ + stoneLaw ρ := by
  let : (stoneLaw σ).Regular := (rawChargeRadon σ).2
  let : (stoneLaw τ).Regular := (rawChargeRadon τ).2
  let : (stoneLaw ρ).Regular := (rawChargeRadon ρ).2
  let : (stoneLaw σ + stoneLaw τ).Regular := regular_of_finite_innerRegular _
  let : (stoneLaw ρ + stoneLaw ρ).Regular := regular_of_finite_innerRegular _
  apply finiteRegular_eq_of_clopen_basis _ _ (rawStoneHat_basis_all_clopens B)
  intro C hC
  obtain ⟨E, rfl⟩ := rawStoneHat_surj_clopen B hC
  simpa only [Measure.add_apply, stoneLaw, rawChargeRadon_hat] using he E

private theorem stoneLaw_of_measure (ν : Measure (RawStoneSpace B))
    (hf : IsFiniteMeasure ν) (hr : ν.Regular) :
    stoneLaw (radonRawCharge (A := B) ⟨⟨ν,hf⟩,hr⟩) = ν := by
  rw [stoneLaw, rawChargeRadon_of_radonRawCharge]
  rfl

/-- Extremes exist even before any nonatomicity hypothesis. -/
theorem chargeExtreme_exists (m : FinitePositiveEventCharge A) (h : A.events ⊆ B.events) :
    ∃ ρ : FinitePositiveEventCharge B, ChargeExtreme m h ρ := by
  let : (stoneLaw m).Regular := (rawChargeRadon m).2
  obtain ⟨ν, hf, hr, hp, he⟩ := compactRadon_extreme_lift
    (rawStoneRestrict A h) (rawStoneRestrict_surjective A h) (stoneLaw m)
  let ρ := radonRawCharge (A := B) ⟨⟨ν,hf⟩,hr⟩
  have hρ : stoneLaw ρ = ν := stoneLaw_of_measure ν hf hr
  refine ⟨ρ, (rawChargeRadon_map_iff m h ρ).mp ?_, ?_⟩
  · exact (congrArg (Measure.map (rawStoneRestrict A h)) hρ).trans hp
  intro σ τ hσ hτ ham
  have hsum : stoneLaw σ + stoneLaw τ = ν + ν := by
    rw [← hρ]
    exact stoneLaw_midpoint ham
  obtain ⟨hs, ht⟩ := he (stoneLaw σ) (stoneLaw τ) inferInstance inferInstance
    (rawChargeRadon σ).2 (rawChargeRadon τ).2
    ((rawChargeRadon_map_iff m h σ).mpr hσ) ((rawChargeRadon_map_iff m h τ).mpr hτ) hsum
  exact ⟨charge_eq_of_stoneLaw_eq (hs.trans hρ.symm), charge_eq_of_stoneLaw_eq (ht.trans hρ.symm)⟩

variable {m : FinitePositiveEventCharge A} {h : A.events ⊆ B.events}
    {ρ : FinitePositiveEventCharge B}

private theorem stoneLaw_extreme (he : ChargeExtreme m h ρ) :
    MidpointExtremeLift {σ | σ.map (rawStoneRestrict A h) = stoneLaw m} (stoneLaw ρ) := by
  let : (stoneLaw ρ).Regular := (rawChargeRadon ρ).2
  apply compactRadon_midpointExtreme_all_lifts
  intro σ τ hsf htf hsr htr hσ hτ hsum
  let s := radonRawCharge (A := B) ⟨⟨σ,hsf⟩,hsr⟩
  let t := radonRawCharge (A := B) ⟨⟨τ,htf⟩,htr⟩
  have hs : stoneLaw s = σ := stoneLaw_of_measure σ hsf hsr
  have ht : stoneLaw t = τ := stoneLaw_of_measure τ htf htr
  have hse := (rawChargeRadon_map_iff m h s).mp
    ((congrArg (Measure.map (rawStoneRestrict A h)) hs).trans hσ)
  have hte := (rawChargeRadon_map_iff m h t).mp
    ((congrArg (Measure.map (rawStoneRestrict A h)) ht).trans hτ)
  have hval (E : B.Event) : s.value E + t.value E = ρ.value E + ρ.value E := by
    have hh := congrArg (fun μ : Measure (RawStoneSpace B) => μ (rawStoneHat B E)) hsum
    change σ (rawStoneHat B E) + τ (rawStoneHat B E) = ρ.value E + ρ.value E
    simpa only [Measure.add_apply, stoneLaw, rawChargeRadon_hat] using hh
  obtain ⟨es, et⟩ := he.2 s t hse hte hval
  exact ⟨hs.symm.trans (congrArg stoneLaw es), ht.symm.trans (congrArg stoneLaw et)⟩

theorem stoneLaw_trace (he : ChargeExtreme m h ρ) :
    EventTrace (rawStoneRestrict A h) (stoneLaw ρ) := by
  let p := rawStoneRestrict A h
  let F : Set (Measure (RawStoneSpace B)) := {σ | σ.map p = stoneLaw m}
  have hm : (stoneLaw ρ).map p = stoneLaw m := (rawChargeRadon_map_iff m h ρ).mpr he.1
  have hM : ∀ ⦃σ : Measure (RawStoneSpace B)⦄, σ ∈ F → σ.map p = (stoneLaw ρ).map p :=
    fun {σ} hσ => (show σ.map p = stoneLaw m from hσ).trans hm.symm
  have hSat : SameMarginalACSaturatedAt p F (stoneLaw ρ) := fun _ _ hσ => hσ.trans hm
  exact (midpointExtremeLift_iff_eventTrace p p.continuous.measurable F
    (stoneLaw ρ) hM hSat).mp (stoneLaw_extreme he)

private theorem hat_approx (μ : Measure (RawStoneSpace A)) [IsFiniteMeasure μ] [μ.Regular]
    {D : Set (RawStoneSpace A)} (hD : MeasurableSet D) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ U : A.Event, μ (D ∆ rawStoneHat A U) < δ := by
  have hhalf := (ENNReal.half_pos hδ).ne'
  obtain ⟨K, hKD, hK, hk⟩ := hD.exists_isCompact_sdiff_lt (measure_ne_top μ D) hhalf
  obtain ⟨V, hDV, hV, _, hv⟩ := hD.exists_isOpen_sdiff_lt (measure_ne_top μ D) hhalf
  obtain ⟨C, hKC, hCV⟩ := compact_has_clopen_neighborhood hK hV (hKD.trans hDV)
    (rawStoneHat_basis_all_clopens A)
  obtain ⟨U, hU⟩ := rawStoneHat_surj_clopen A C.isClopen
  refine ⟨U, ?_⟩
  rw [hU, Set.symmDiff_def]
  calc
    μ ((D \ C) ∪ (C \ D)) ≤ μ (D \ C) + μ (C \ D) := measure_union_le _ _
    _ < δ / 2 + δ / 2 := ENNReal.add_lt_add
      ((measure_mono (sdiff_subset_sdiff Subset.rfl hKC)).trans_lt hk)
      ((measure_mono (sdiff_subset_sdiff hCV Subset.rfl)).trans_lt hv)
    _ = δ := ENNReal.add_halves _

private theorem chargeDiff_hat (h : A.events ⊆ B.events) (E : B.Event) (U : A.Event) :
    rawStoneHat B (chargeDiff h E U) =
      rawStoneHat B E ∆ ((rawStoneRestrict A h) ⁻¹' rawStoneHat A U) := by
  rw [rawStoneRestrict_hat]
  apply rawStone_clopen_eq_of_trace B (rawStoneHat_isClopen B _)
  · have hE := rawStoneHat_isClopen B E
    have hU := rawStoneHat_isClopen B ⟨U.1, h U.2⟩
    exact (hE.inter hU.compl).union (hU.inter hE.compl)
  rw [preimage_symmDiff, rawStoneHat_preimage, rawStoneHat_preimage, rawStoneHat_preimage]
  rfl

/-- An extreme charge extension has a base representative in the measure completion
for each event. This conclusion uses all positive extensions in the midpoint test. -/
theorem ChargeExtreme.deterministic (he : ChargeExtreme m h ρ) :
    ChargeDeterministic m h ρ := by
  let : (stoneLaw m).Regular := (rawChargeRadon m).2
  refine ⟨he.1, ?_⟩
  intro E ε hε
  obtain ⟨D, hD, hED⟩ := stoneLaw_trace he (rawStoneHat B E)
    (rawStoneHat_isClopen B E).isClosed.measurableSet
  obtain ⟨U, hU⟩ := hat_approx (stoneLaw m) hD (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨U, ENNReal.toReal_lt_of_lt_ofReal ?_⟩
  let p := rawStoneRestrict A h
  have hm : (stoneLaw ρ).map p = stoneLaw m := (rawChargeRadon_map_iff m h ρ).mpr he.1
  calc
    ρ.value (chargeDiff h E U) = stoneLaw ρ (rawStoneHat B (chargeDiff h E U)) :=
      (rawChargeRadon_hat ρ _).symm
    _ = stoneLaw ρ (rawStoneHat B E ∆ (p ⁻¹' rawStoneHat A U)) := by rw [chargeDiff_hat]
    _ = stoneLaw ρ ((p ⁻¹' D) ∆ (p ⁻¹' rawStoneHat A U)) :=
      measure_congr (ae_eq_set_symmDiff hED Filter.EventuallyEq.rfl)
    _ = (stoneLaw ρ).map p (D ∆ rawStoneHat A U) := by
      rw [Measure.map_apply p.continuous.measurable
        (hD.symmDiff (rawStoneHat_isClopen A U).isClosed.measurableSet), preimage_symmDiff]
    _ < ENNReal.ofReal ε := by rw [hm]; exact hU

#print axioms chargeExtreme_exists
#print axioms ChargeExtreme.deterministic

/-- Event masses compared through one common base event. -/
theorem charge_abs_sub_le (he : RawChargeExtends m h ρ) (E : B.Event) (U : A.Event) :
    |(ρ.value E).toReal - (m.value U).toReal| ≤ (ρ.value (chargeDiff h E U)).toReal := by
  rw [← he U, ← rawChargeRadon_hat ρ E, ← rawChargeRadon_hat ρ ⟨U.1, h U.2⟩,
    ← rawChargeRadon_hat ρ (chargeDiff h E U), chargeDiff_hat, rawStoneRestrict_hat]
  exact abs_measureReal_sub_le_measureReal_symmDiff (μ := stoneLaw ρ)
    (rawStoneHat_isClopen B E).isClosed.measurableSet.nullMeasurableSet
    (rawStoneHat_isClopen B ⟨U.1, h U.2⟩).isClosed.measurableSet.nullMeasurableSet

variable {σ τ : FinitePositiveEventCharge B}

theorem charge_abs_sub_le_via_base (hσ : RawChargeExtends m h σ) (hρ : RawChargeExtends m h ρ)
    (E : B.Event) (U : A.Event) :
    |(σ.value E).toReal - (ρ.value E).toReal| ≤
      (σ.value (chargeDiff h E U)).toReal + (ρ.value (chargeDiff h E U)).toReal := by
  apply (abs_sub_le _ (m.value U).toReal _).trans
  rw [abs_sub_comm (m.value U).toReal]
  exact add_le_add (charge_abs_sub_le hσ E U) (charge_abs_sub_le hρ E U)

theorem charge_midpoint_le_two
    (hm : ∀ E : B.Event, σ.value E + τ.value E = ρ.value E + ρ.value E) (E : B.Event) :
    (σ.value E).toReal ≤ 2 * (ρ.value E).toReal := by
  rw [two_mul, ← ENNReal.toReal_add (ρ.finite E) (ρ.finite E), ← hm E,
    ENNReal.toReal_add (σ.finite E) (τ.finite E)]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem charge_midpoint_abs_sub_le (hσ : RawChargeExtends m h σ) (hρ : RawChargeExtends m h ρ)
    (hm : ∀ E : B.Event, σ.value E + τ.value E = ρ.value E + ρ.value E)
    (E : B.Event) (U : A.Event) :
    |(σ.value E).toReal - (ρ.value E).toReal| ≤ 3 * (ρ.value (chargeDiff h E U)).toReal := by
  apply (charge_abs_sub_le_via_base hσ hρ E U).trans
  linarith only [charge_midpoint_le_two hm (chargeDiff h E U)]

private theorem midpoint_left_eq (he : ChargeDeterministic m h ρ) (hσ : RawChargeExtends m h σ)
    (hm : ∀ E : B.Event, σ.value E + τ.value E = ρ.value E + ρ.value E) : σ = ρ := by
  apply FinitePositiveEventCharge.ext_value
  intro E
  apply (ENNReal.toReal_eq_toReal_iff' (σ.finite E) (ρ.finite E)).mp
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨U, hU⟩ := he.2 E _ (div_pos hp (by norm_num : (0 : ℝ) < 3))
  linarith only [hU, charge_midpoint_abs_sub_le hσ he.1 hm E U]

/-- Approximation by the base forces the midpoint in the unrestricted extension set
to be trivial, including for zero total mass. -/
theorem ChargeDeterministic.extreme (he : ChargeDeterministic m h ρ) :
    ChargeExtreme m h ρ := by
  refine ⟨he.1, fun σ τ hσ hτ hm => ⟨midpoint_left_eq he hσ hm, ?_⟩⟩
  exact midpoint_left_eq (τ := σ) he hτ (fun E => (add_comm _ _).trans (hm E))

theorem chargeExtreme_iff_deterministic :
    ChargeExtreme m h ρ ↔ ChargeDeterministic m h ρ :=
  ⟨ChargeExtreme.deterministic, ChargeDeterministic.extreme⟩

#print axioms chargeExtreme_iff_deterministic

end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

@[expose] public section
set_option linter.unusedSectionVars false

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped symmDiff ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open ProbabilityAlgebra
variable {M : Type*} [CompleteBooleanAlgebra M] [MetricSpace M] [ProbabilityAlgebra M]
variable {Ω : Type*} {A B : ConcreteSetAlgebra Ω} {I : Type*}

/-- Unrestricted extremes on the original events, with the topology of
convergence on each event. -/
@[ext] structure WeakBoundary (m : FinitePositiveEventCharge A) (h : A.events ⊆ B.events) where
  law : FinitePositiveEventCharge B
  extreme : ChargeExtreme m h law

variable {m : FinitePositiveEventCharge A} {h : A.events ⊆ B.events} {f : A.Event → M}
def WeakBoundary.values (x : WeakBoundary m h) : B.Event → ℝ :=
  fun E => (x.law.value E).toReal

instance : TopologicalSpace (WeakBoundary m h) :=
  TopologicalSpace.induced WeakBoundary.values inferInstance

theorem values_continuous :
    Continuous (WeakBoundary.values (m := m) (h := h)) := continuous_induced_dom

theorem values_inj : Injective (WeakBoundary.values (m := m) (h := h)) := by
  intro x y he
  apply WeakBoundary.ext
  apply FinitePositiveEventCharge.ext_value
  intro E
  exact (ENNReal.toReal_eq_toReal_iff' (x.law.finite E) (y.law.finite E)).mp (congrFun he E)

theorem readout_dist (u : readouts h f) (E : B.Event) (U : A.Event) :
    dist (u.1 E) (f U) = mass (u.1 (chargeDiff h E U)) := by
  rw [← u.2.2 U, dist_eq]
  exact (congrArg mass (u.2.1.delta E (evBase h U))).symm

def realize (hd : DenseRange f) (hm : ∀ U, (m.value U).toReal = mass (f U))
    (u : readouts h f) : WeakBoundary m h where
  law := u.2.1.charge
  extreme := by
    apply ChargeDeterministic.extreme
    constructor
    · intro U
      refine (ENNReal.toReal_eq_toReal_iff' (u.2.1.charge.finite _) (m.finite U)).mp ?_
      rw [u.2.1.real_charge, hm, ← u.2.2 U]
      rfl
    · intro E ε he
      obtain ⟨U,hU⟩ := hd.exists_dist_lt (u.1 E) he
      exact ⟨U,by rw [u.2.1.real_charge, ← readout_dist]; exact hU⟩

theorem readout_unique (hd : DenseRange f) {u v : readouts h f}
    (he : ∀ E, mass (u.1 E) = mass (v.1 E)) : u = v := by
  apply Subtype.ext
  funext E
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨U,hU⟩ := hd.exists_dist_lt (u.1 E) (half_pos hε)
  have hd' : dist (u.1 E) (f U) = dist (v.1 E) (f U) := by
    rw [readout_dist, readout_dist, he]
  have t := dist_triangle (u.1 E) (f U) (v.1 E)
  rw [dist_comm (f U)] at t
  linarith

theorem readout_continuous {X : Type*} [TopologicalSpace X] (hd : DenseRange f)
    {g : X → readouts h f} (hg : ∀ E, Continuous fun x => mass ((g x).1 E)) :
    Continuous g := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro E
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨U,hU⟩ := hd.exists_dist_lt ((g x).1 E) (half_pos he)
  have hc : Continuous (fun y => dist ((g y).1 E) (f U)) := by
    simp_rw [readout_dist]
    exact hg _
  filter_upwards [(hc.tendsto x).eventually (gt_mem_nhds hU)] with y hy
  change dist ((g y).1 E) (f U) < ε / 2 at hy
  have t := dist_triangle ((g y).1 E) (f U) ((g x).1 E)
  rw [dist_comm (f U)] at t
  change dist ((g y).1 E) ((g x).1 E) < ε
  linarith

def boundaryEquiv (hd : DenseRange f) (hm : ∀ U, (m.value U).toReal = mass (f U))
    (hs : ∀ x : WeakBoundary m h, ∃ u : readouts h f, ∀ E, x.values E = mass (u.1 E)) :
    readouts h f ≃ₜ WeakBoundary m h := by
  classical
  choose g hg using hs
  refine ⟨⟨realize hd hm, g, fun u => readout_unique hd (fun E =>
    (hg _ E).symm.trans (u.2.1.real_charge E)), fun x =>
      values_inj (funext fun E => ((g x).2.1.real_charge E).trans (hg x E).symm)⟩, ?_, ?_⟩
  · apply continuous_induced_rng.mpr
    apply continuous_pi
    intro E
    exact (continuous_mass.comp ((continuous_apply E).comp continuous_subtype_val)).congr
      (fun u => (u.2.1.real_charge E).symm)
  · apply readout_continuous hd (g := g)
    exact fun E => ((continuous_apply E).comp values_continuous).congr (fun x => hg x E)
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
end

@[expose] public section
set_option linter.unusedSectionVars false


open MeasureTheory Set Function Topology TopologicalSpace
open scoped ENNReal
open InvariantsAndUniversality.MeasureExtensions
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open EventMeasureAlgebra
noncomputable section

set_option maxHeartbeats 500000
attribute [local instance] stoneBorel stoneBorelSpace
variable {Ω : Type*} {A B : ConcreteSetAlgebra Ω}

/-- The base map sends each actual event to the class of its Stone clopen. -/
def stoneBase (m : FinitePositiveEventCharge A) (U : A.Event) :
    EventMeasureAlgebra (stoneLaw m) :=
  ofSet (stoneLaw m) (rawStoneHat_isClopen A U).isOpen.measurableSet

theorem stoneLaw_prob {m : FinitePositiveEventCharge A}
    (hm : m.value ⟨univ,A.univ_mem⟩ = 1) : IsProbabilityMeasure (stoneLaw m) :=
  ⟨(rawChargeRadon_mass m).trans hm⟩

theorem stoneBase_dense (m : FinitePositiveEventCharge A) : DenseRange (stoneBase m) := by
  let : (stoneLaw m).Regular := (rawChargeRadon m).2
  have hd : Dense (range (clopenEvent (stoneLaw m))) :=
    clopenEvent_dense _ (rawStoneHat_basis_all_clopens A)
  apply hd.mono
  rintro _ ⟨C, rfl⟩
  obtain ⟨U,hU⟩ := rawStoneHat_surj_clopen A C.isClopen
  refine ⟨U,Subtype.ext ?_⟩
  exact congrArg (stoneLaw m).restrict hU

theorem stoneBase_boolean (m : FinitePositiveEventCharge A) :
    BooleanReadout (stoneBase m) := by
  constructor
  · rw [← ofSet_bot (stoneLaw m)]
    exact Subtype.ext (congrArg (stoneLaw m).restrict (rawStoneHat_empty A))
  · intro U
    change stoneBase m (evCompl U) = notEvent (stoneLaw m) (stoneBase m U)
    unfold stoneBase
    rw [notEvent_ofSet]
    exact Subtype.ext (congrArg (stoneLaw m).restrict (rawStoneHat_compl A U))
  · intro U V
    unfold stoneBase
    rw [ofSet_sup]
    exact Subtype.ext (congrArg (stoneLaw m).restrict (rawStoneHat_union A U V))

theorem stoneBase_eventMass (m : FinitePositiveEventCharge A) (U : A.Event) :
    (m.value U).toReal = eventMass (stoneBase m U) := by
  rw [stoneBase, eventMass_ofSet, Measure.real]
  exact congrArg ENNReal.toReal (rawChargeRadon_hat m U).symm

theorem stoneBase_mass (m : FinitePositiveEventCharge A) [IsProbabilityMeasure (stoneLaw m)]
    (U : A.Event) : (m.value U).toReal = mass (stoneBase m U) :=
  stoneBase_eventMass m U

private theorem trace_base_iso {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]
    {p : Y → X} (hp : Measurable p) (h : ν.map p = μ) (ht : EventTrace p ν) :
    ∃ e : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν,
      (∀ (D : Set X) (hD : MeasurableSet D), e (ofSet μ hD) = ofSet ν (hp hD)) ∧
      (∀ a, e aᶜ = (e a)ᶜ) ∧ ∀ a, eventMass (e a) = eventMass a := by
  subst μ
  exact ⟨measureAlgebraIso_of_eventTrace hp ν ht,
    fun _ hD => measureAlgebraPullback_ofSet hp ν hD,
    measureAlgebraPullback_complement hp ν,
    fun a => congrArg ENNReal.toReal (measureAlgebraIso_mass hp ν ht a)⟩

/-- Pull back along one inverse measure-algebra isomorphism for all events of
the extension. Its values on the base are the original Stone classes. -/
theorem ChargeExtreme.stoneReadout {m : FinitePositiveEventCharge A}
    [IsProbabilityMeasure (stoneLaw m)] {h : A.events ⊆ B.events}
    {ρ : FinitePositiveEventCharge B} (he : ChargeExtreme m h ρ) :
    ∃ u : B.Event → EventMeasureAlgebra (stoneLaw m), BooleanReadout u ∧
      (∀ U, u (evBase h U) = stoneBase m U) ∧ ∀ E, (ρ.value E).toReal = mass (u E) := by
  have hm : (stoneLaw ρ).map (rawStoneRestrict A h) = stoneLaw m :=
    (rawChargeRadon_map_iff m h ρ).mpr he.1
  obtain ⟨e, hset, hcompl, hmass⟩ := trace_base_iso
    (rawStoneRestrict A h).continuous.measurable hm (stoneLaw_trace he)
  let u (E : B.Event) := e.symm (stoneBase ρ E)
  have hu (E : B.Event) : e (u E) = stoneBase ρ E := e.apply_symm_apply _
  have hB := stoneBase_boolean ρ
  refine ⟨u, ?_, ?_, ?_⟩
  · constructor
    · apply e.injective
      rw [hu, hB.empty, e.map_bot]
    · intro E
      apply e.injective
      rw [hu, hcompl, hu, hB.compl]
    · intro E F
      apply e.injective
      rw [hu, e.map_sup, hu, hu, hB.union]
  · intro U
    apply e.injective
    rw [hu]
    unfold stoneBase
    rw [hset]
    rfl
  · intro E
    change (ρ.value E).toReal = eventMass (u E)
    rw [← hmass (u E), hu, stoneBase_eventMass]

#print axioms stoneBase_dense
#print axioms stoneBase_boolean
#print axioms ChargeExtreme.stoneReadout
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

@[expose] public section
set_option linter.unusedSectionVars false

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped symmDiff ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open ProbabilityAlgebra
variable {M : Type*} [CompleteBooleanAlgebra M] [MetricSpace M] [ProbabilityAlgebra M]
variable {Ω : Type*} {A B : ConcreteSetAlgebra Ω} {I : Type*}

attribute [local instance] stoneBorel stoneBorelSpace
set_option maxHeartbeats 900000

/-- The first weak-star direction, with exactly the original Boolean algebra of
extension events as the coordinate set. -/
theorem weakStar_forward (m : FinitePositiveEventCharge A)
    [IsProbabilityMeasure (stoneLaw m)] [NullSingletonClass (stoneLaw m)]
    (h : A.events ⊆ B.events) :
    let K := readouts h (stoneBase m)
    DenselyOrdered (EventMeasureAlgebra (stoneLaw m)) ∧
      K.Nonempty ∧ IsClosed K ∧ Stable K ∧
      ∃ e : K ≃ₜ WeakBoundary m h,
        (∀ u E, (e u).values E = mass (u.1 E)) ∧
        ∀ u v, eventTV (e u).law (e v).law = mass (disagreement u.1 v.1) := by
  let : (stoneLaw m).Regular := (rawChargeRadon m).2
  let K := readouts h (stoneBase m)
  have hs (x : WeakBoundary m h) : ∃ u : K, ∀ E, x.values E = mass (u.1 E) := by
    obtain ⟨u,hu,eu,mu⟩ := x.extreme.stoneReadout
    exact ⟨⟨u,hu,eu⟩,mu⟩
  obtain ⟨ρ,hρ⟩ := chargeExtreme_exists m h
  obtain ⟨u,_⟩ := hs ⟨ρ,hρ⟩
  refine ⟨event_denselyOrdered _ (rawStoneHat_basis_all_clopens A), ⟨_,u.2⟩,
    closed_readouts _ _,stable_readouts _ _,
    boundaryEquiv (stoneBase_dense m) (stoneBase_mass m) hs,?_,?_⟩
  · exact fun v E => v.2.1.real_charge E
  · exact fun v w => variation_eq v.2.1 w.2.1 (stoneBase_dense m) h v.2.2 w.2.2

theorem fullBase [CompleteSpace M] [DenselyOrdered M] {f : A.Event → M}
    (hf : BooleanReadout f) (sf : Surjective f) (h : A.events ⊆ B.events) :
    NullSingletonClass (stoneLaw hf.charge) ∧
    ∃ e : readouts h f ≃ₜ WeakBoundary hf.charge h,
      (∀ u E, (e u).values E = mass (u.1 E)) ∧
      ∀ u v, eventTV (e u).law (e v).law = mass (disagreement u.1 v.1) := by
  let m := hf.charge
  let : IsProbabilityMeasure (stoneLaw m) := stoneLaw_prob hf.probability
  obtain ⟨e,he,hme⟩ := identifyBase hf (stoneBase_boolean m) sf (stoneBase_dense m)
    (fun E => (hf.real_charge E).symm.trans (stoneBase_mass m E))
  have hs (x : WeakBoundary m h) : ∃ u : readouts h f, ∀ E, x.values E = mass (u.1 E) := by
    obtain ⟨u,hu,eu,mu⟩ := x.extreme.stoneReadout
    obtain ⟨v,hv,ev,mv⟩ := transferReadout e he hme hu eu
    exact ⟨⟨v,hv,ev⟩,fun E => (mu E).trans (mv E)⟩
  exact ⟨nullSingletonClass_of_event_denselyOrdered (stoneLaw m)
      ((denselyOrdered_iff_of_orderIsoClass e).mp inferInstance),
    boundaryEquiv sf.denseRange hf.real_charge hs,fun v E => v.2.1.real_charge E,
    fun v w => variation_eq v.2.1 w.2.1 sf.denseRange h v.2.2 w.2.2⟩

open Representation in
/-- A concrete realization of every nonempty closed pasting-stable subspace.
The two event algebras and their inclusion are fixed by K. -/
theorem weakStar_converse [CompleteSpace M] [DenselyOrdered M]
    (K : Set (I → M)) (hne : K.Nonempty) (hc : IsClosed K) (hp : Stable K) :
    ∃ m : FinitePositiveEventCharge (base K),
      m.value ⟨univ,(base K).univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ∃ e : K ≃ₜ WeakBoundary m (inclusion K),
        (∀ u t, (e u).values (event K t) = mass (t.eval u.1)) ∧
        ∀ u v, eventTV (e u).law (e v).law = mass (disagreement u.1 v.1) := by
  let x : K := ⟨hne.choose,hne.choose_spec⟩
  have hf := base_boolean K x
  obtain ⟨hn,e,he,ht⟩ := fullBase hf (base_surj K x) (inclusion K)
  refine ⟨hf.charge,hf.probability,hn,(evaluateHomeomorph K hc hp x).trans e,?_,?_⟩
  · intro y t
    exact (he (model K x y) (event K t)).trans (congrArg mass (evaluate_event K y t))
  · intro y z
    exact (ht (model K x y) (model K x z)).trans (congrArg mass (model_disagreement K x y z))
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
end


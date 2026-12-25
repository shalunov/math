import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Set Function Filter MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open scoped Classical Topology

namespace InvariantsUniversality.PrimeExtension.SingleRows

noncomputable section

abbrev Tape := ℕ → Bool

def mix (s : Set ℕ) (x y : Tape) : Tape :=
  fun i => if i.unpair.1 ∈ s then x i else y i

theorem continuous_mix (s : Set ℕ) : Continuous (fun p : Tape × Tape => mix s p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i.unpair.1 ∈ s
  · simpa only [mix, ite_eq_left hi, Function.comp_def] using (continuous_apply i).comp
      (continuous_fst : Continuous (@Prod.fst Tape Tape))
  · simpa only [mix, ite_eq_right hi, Function.comp_def] using (continuous_apply i).comp
      (continuous_snd : Continuous (@Prod.snd Tape Tape))

theorem measurable_mix (s : Set ℕ) : Measurable (fun p : Tape × Tape => mix s p.1 p.2) :=
  (continuous_mix s).measurable

structure Law where
  one : Filter Tape
  two : Filter (Tape × Tape)
  [ci : CountableInterFilter one]
  [nb : one.NeBot]
  sections : ∀ {P : Tape × Tape → Prop}, (∀ᶠ p in two, P p) →
    ∀ᶠ x in one, ∀ᶠ y in one, P (x,y)
  join : ∀ {P : Tape × Tape → Prop}, MeasurableSet {p | P p} →
    (∀ᶠ x in one, ∀ᶠ y in one, P (x,y)) → ∀ᶠ p in two, P p
  splice : ∀ (s : Set ℕ) {P : Tape → Prop},
    (∀ᶠ p in two, P (mix s p.1 p.2)) ↔ ∀ᶠ x in one, P x

attribute [instance] Law.ci Law.nb

section Sections

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [SecondCountableTopology Y] {P : X × Y → Prop}

private theorem residual_open {U : Set (X × Y)} (ho : IsOpen U) (hd : Dense U) :
    ∀ᶠ x in residual X, ∀ᶠ y in residual Y, (x,y) ∈ U := by
  let B := {V : Set Y | V ∈ countableBasis Y ∧ V.Nonempty}
  let : Countable B := ((countable_countableBasis Y).mono
    (show B ⊆ countableBasis Y from fun _ h => h.1)).to_subtype
  have hit (V : B) : ∀ᶠ x in residual X, ∃ y ∈ V.val, (x,y) ∈ U := by
    have hv := (isBasis_countableBasis Y).isOpen V.property.1
    refine Filter.mem_of_superset (x := Prod.fst '' (U ∩ univ ×ˢ V.val)) ?_ ?_
    · apply residual_of_dense_open (isOpenMap_fst _ (ho.inter (isOpen_univ.prod hv)))
      refine dense_iff_inter_open.mpr fun W hw ne => ?_
      obtain ⟨⟨x,y⟩, h, hU⟩ := hd.inter_open_nonempty _ (hw.prod hv) (ne.prod V.property.2)
      exact ⟨x,h.1,⟨(x,y),⟨hU,mem_univ _,h.2⟩,rfl⟩⟩
    · rintro _ ⟨⟨x,y⟩,⟨hU,_,hy⟩,rfl⟩
      exact ⟨y,hy,hU⟩
  refine (eventually_countable_forall.mpr hit).mono fun x hx =>
    residual_of_dense_open (ho.preimage (continuous_const.prodMk continuous_id)) ?_
  exact (isBasis_countableBasis Y).dense_iff.mpr fun V hv ne => hx ⟨V,hv,ne⟩

theorem residual_sections (h : ∀ᶠ p in residual (X × Y), P p) :
    ∀ᶠ x in residual X, ∀ᶠ y in residual Y, P (x,y) := by
  obtain ⟨S,ho,hd,hc,hs⟩ := mem_residual_iff.mp h
  let : Countable S := hc.to_subtype
  have hg (U : S) := residual_open (ho U U.property) (hd U U.property)
  refine (eventually_countable_forall.mpr hg).mono fun x hx =>
    (eventually_countable_forall.mpr hx).mono fun y hy => hs ?_
  exact mem_sInter.mpr fun U hU => hy ⟨U,hU⟩

theorem residual_join [BaireSpace X] [BaireSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace (X × Y)]
    (m : MeasurableSet {p | P p}) (h : ∀ᶠ x in residual X, ∀ᶠ y in residual Y, P (x,y)) :
    ∀ᶠ p in residual (X × Y), P p := by
  obtain ⟨U,ho,he⟩ := m.compl.residualEq_isOpen
  have empty : ¬ U.Nonempty := by
    rintro ⟨⟨x,y⟩,hxy⟩
    obtain ⟨V,W,hV,hW,hx,hy,sub⟩ := isOpen_prod_iff.mp ho x y hxy
    obtain ⟨a,ha,pa,ea⟩ := (dense_of_mem_residual
      (h.and (residual_sections he.mem_iff))).inter_open_nonempty V hV ⟨x,hx⟩
    obtain ⟨b,hb,pb,eb⟩ := (dense_of_mem_residual (pa.and ea)).inter_open_nonempty W hW ⟨y,hy⟩
    exact eb.mpr (sub ⟨ha,hb⟩) pb
  exact he.mem_iff.mono fun p hp => not_not.mp fun hn => empty ⟨p,hp.mp hn⟩

end Sections

private def shear (s : Set ℕ) (p : Tape × Tape) : Tape × Tape :=
  (p.1, fun i => if i.unpair.1 ∈ s ∧ p.1 i then !p.2 i else p.2 i)

private theorem shear_cont (s : Set ℕ) : Continuous (shear s) := by
  refine continuous_fst.prodMk (continuous_pi fun i => ?_)
  let f (b : Bool × Bool) := if i.unpair.1 ∈ s ∧ b.1 then !b.2 else b.2
  change Continuous (f ∘ fun p : Tape × Tape => (p.1 i,p.2 i))
  exact (continuous_of_discreteTopology : Continuous f).comp
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

private theorem shear_inv (s : Set ℕ) : Involutive (shear s) := by
  intro p
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases h : i.unpair.1 ∈ s ∧ p.1 i <;> simp [shear,h]

/-- Splicing is the second projection after two reversible shears.
This gives both implications even for predicates without a regularity assumption. -/
private theorem splice_iff {l : Filter Tape} {L : Filter (Tape × Tape)}
    (hs : ∀ s, Tendsto (shear s) L L) (hw : Tendsto Prod.swap L L)
    (hd : Tendsto Prod.snd L l)
    (hr : ∀ {P : Tape → Prop}, (∀ᶠ p in L, P p.2) → ∀ᶠ x in l, P x)
    (s : Set ℕ) {P : Tape → Prop} :
    (∀ᶠ p in L, P (mix s p.1 p.2)) ↔ ∀ᶠ x in l, P x := by
  have inv {f : (Tape × Tape) → (Tape × Tape)} (hf : Tendsto f L L) (hi : Involutive f)
      (Q : Tape × Tape → Prop) : (∀ᶠ p in L, Q (f p)) ↔ ∀ᶠ p in L, Q p :=
    ⟨fun h => (hf.eventually h).mono fun p hp => by rwa [hi p] at hp, hf.eventually⟩
  have eq (p : Tape × Tape) :
      mix s p.1 p.2 = (shear s (shear univ p.swap).swap).2 := by
    funext i
    by_cases h : i.unpair.1 ∈ s <;> cases hx : p.1 i <;> cases hy : p.2 i <;>
      simp [shear,mix,h,hx,hy]
  simp_rw [eq]
  exact (inv hw Prod.swap_swap (fun p => P (shear s (shear univ p).swap).2)).trans
    ((inv (hs univ) (shear_inv _) (fun p => P (shear s p.swap).2)).trans
      ((inv hw Prod.swap_swap (fun p => P (shear s p).2)).trans
        ((inv (hs s) (shear_inv _) (fun p => P p.2)).trans ⟨hr,hd.eventually⟩)))

def category : Law where
  one := residual Tape
  two := residual (Tape × Tape)
  nb := by
    refine ⟨fun e => ?_⟩
    have h : (∅ : Set Tape) ∈ residual Tape := by rw [e]; trivial
    exact (dense_of_mem_residual h).nonempty.ne_empty rfl
  sections := residual_sections
  join := residual_join
  splice := by
    refine splice_iff (fun s => ?_)
      (tendsto_residual_of_isOpenMap continuous_swap (Homeomorph.prodComm Tape Tape).isOpenMap)
      (tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd) ?_
    · let h : (Tape × Tape) ≃ₜ (Tape × Tape) :=
        ⟨⟨shear s,shear s,shear_inv s,shear_inv s⟩,shear_cont s,shear_cont s⟩
      exact tendsto_residual_of_isOpenMap h.continuous h.isOpenMap
    · intro P h
      obtain ⟨_,hp⟩ := (dense_of_mem_residual (residual_sections h)).nonempty
      exact hp

def haar (μ : Measure Tape) [IsProbabilityMeasure μ]
    (ht : ∀ a : Tape, μ.map (fun x i => if a i then !x i else x i) = μ) : Law where
  one := ae μ
  two := ae (μ.prod μ)
  sections := ae_ae_of_ae_prod
  join := fun h => (ae_prod_iff_ae_ae h).mpr
  splice := by
    refine splice_iff (fun s => ?_) measurePreserving_swap.quasiMeasurePreserving.tendsto_ae
      measurePreserving_snd.quasiMeasurePreserving.tendsto_ae
      (fun h => (ae_ae_of_ae_prod h).exists.choose_spec)
    have m := (shear_cont s).measurable
    have hp : MeasurePreserving (shear s) (μ.prod μ) (μ.prod μ) := by
      refine ⟨m, Measure.ext fun U hu => ?_⟩
      rw [Measure.map_apply m hu, Measure.prod_apply (m hu), Measure.prod_apply hu]
      apply congrArg (fun g : Tape → ENNReal => ∫⁻ x, g x ∂μ)
      funext x
      let a : Tape := fun i => decide (i.unpair.1 ∈ s ∧ x i)
      have t := congrArg (fun ν : Measure Tape => ν (Prod.mk x ⁻¹' U)) (ht a)
      change μ.map _ (Prod.mk x ⁻¹' U) = μ (Prod.mk x ⁻¹' U) at t
      have mc : Measurable (fun y : Tape => fun i => if a i then !y i else y i) := by
        apply measurable_pi_iff.mpr
        intro i
        exact (measurable_of_countable (fun b : Bool => if a i then !b else b)).comp
          (measurable_pi_apply i)
      rw [Measure.map_apply mc (measurable_prodMk_left hu)] at t
      simpa only [shear,a,decide_eq_true_eq,preimage_preimage,Function.comp_def] using t
    exact hp.quasiMeasurePreserving.tendsto_ae

end
#print axioms measurable_mix
#print axioms residual_sections
#print axioms residual_join
#print axioms category
#print axioms haar
end InvariantsUniversality.PrimeExtension.SingleRows

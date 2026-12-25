import IU232Laws
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Sections for an infinite set of rows. Keep independent unused complements
in the product, so the forward implication needs no measurable isomorphism graph. -/

open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped Classical Topology
namespace InvariantsUniversality.PrimeExtension.SingleRows
noncomputable section

variable {a s : Set ℕ}

def freeze (e : ℕ ≃ a) (x y : Tape) : Tape :=
  fun i => if h : i.unpair.1 ∈ a then y (Nat.pair (e.symm ⟨i.unpair.1,h⟩) i.unpair.2) else x i

theorem continuous_freeze (e : ℕ ≃ a) :
    Continuous (fun p : Tape × Tape => freeze e p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases h : i.unpair.1 ∈ a
  · simp only [freeze, dite_eq_left h]
    exact (continuous_apply _).comp continuous_snd
  · simp only [freeze, dite_eq_right h]
    exact (continuous_apply _).comp continuous_fst

theorem measurable_freeze (e : ℕ ≃ a) (x : Tape) : Measurable (freeze e x) :=
  (continuous_freeze e).measurable.comp (measurable_const.prodMk measurable_id)

private def cut (e : ℕ ≃ a) (x : Tape) : Tape :=
  fun i => x (Nat.pair (e i.unpair.1).val i.unpair.2)

private theorem swap_twice (e : ℕ ≃ a) (x y : Tape) :
    freeze e (freeze e x y) (cut e x) = x ∧ cut e (freeze e x y) = y := by
  constructor <;> funext i
  · by_cases h : i.unpair.1 ∈ a <;> simp [freeze, cut, h]
  · simp [cut, freeze]

private theorem resample (e : ℕ ≃ a) (hs : s ⊆ a) (x y w z : Tape) :
    mix s (freeze e w z) (freeze e x y) =
      freeze e x (mix {n | (e n).val ∈ s} z y) := by
  funext i
  by_cases hi : i.unpair.1 ∈ a
  · simp [mix, freeze, hi]
  · have no : i.unpair.1 ∉ s := fun h => hi (hs h)
    simp [mix, freeze, hi, no]

private abbrev D := Tape × Tape
private abbrev Q := D × D

private def exchange (e : ℕ ≃ a) (q : Q) : Q :=
  ((freeze e q.1.1 q.2.1, freeze e q.1.2 q.2.2), (cut e q.1.1, cut e q.1.2))

private theorem invol (e : ℕ ≃ a) : Involutive (exchange e) := by
  rintro ⟨⟨x,w⟩,y,z⟩
  exact Prod.ext (Prod.ext (swap_twice e x y).1 (swap_twice e w z).1)
    (Prod.ext (swap_twice e x y).2 (swap_twice e w z).2)

private theorem exchange_cont (e : ℕ ≃ a) : Continuous (exchange e) := by
  have c : Continuous (cut e) := continuous_pi fun _ => continuous_apply _
  exact ((continuous_freeze e |>.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
    (continuous_freeze e |>.comp (continuous_fst.snd.prodMk continuous_snd.snd))).prodMk
      ((c.comp continuous_fst.fst).prodMk (c.comp continuous_fst.snd))

/-- The product of two independent banks, with the law of the four-coordinate
permutation that exchanges selected rows of the first pair with the second pair. -/
def CanFreeze (L : Law) : Prop :=
  ∃ f : Filter Q, (∀ {P : Q → Prop}, (∀ᶠ p in f, P p) →
      ∀ᶠ x in L.two, ∀ᶠ y in L.two, P (x,y)) ∧
    (∀ {P : Q → Prop}, MeasurableSet {p | P p} →
      (∀ᶠ x in L.two, ∀ᶠ y in L.two, P (x,y)) → ∀ᶠ p in f, P p) ∧
    Tendsto Prod.fst f L.two ∧ ∀ {b : Set ℕ} (e : ℕ ≃ b), Tendsto (exchange e) f f

theorem freeze_forward {L : Law} (hL : CanFreeze L) (e : ℕ ≃ a) (hs : s ⊆ a)
    {P : Tape → Tape → Prop} (h : ∀ᶠ p in L.two, P p.1 (mix s p.2 p.1)) :
    ∀ᶠ x in L.one, ∀ᶠ p in L.two, P (freeze e x p.1)
      (freeze e x (mix {n | (e n).val ∈ s} p.2 p.1)) := by
  obtain ⟨_,sec,_,fst,tr⟩ := hL
  refine (L.sections (sec ((tr e).eventually (fst.eventually h)))).mono fun x hx => ?_
  obtain ⟨w,hw⟩ := hx.exists
  refine hw.mono fun p hp => ?_
  rw [← resample e hs x p.1 w p.2]
  exact hp

theorem unfreeze {L : Law} (hL : CanFreeze L) (e : ℕ ≃ a) {P : Tape → Tape → Prop}
    (m : MeasurableSet {p : Tape × Tape | P p.1 p.2})
    (h : ∀ᶠ x in L.one, ∀ᶠ p in L.two, P (freeze e x p.1) (freeze e x p.2)) :
    ∀ᶠ p in L.two, P p.1 (mix a p.2 p.1) := by
  obtain ⟨f,sec,join,_,tr⟩ := hL
  have hp : ∀ᶠ x in L.two, ∀ᶠ p in L.two, P (freeze e x.1 p.1) (freeze e x.1 p.2) := by
    have u (x y : Tape) : mix univ x y = x := by funext i; simp [mix]
    simpa only [u] using
      ((L.splice univ (P := fun x => ∀ᶠ p in L.two, P (freeze e x p.1) (freeze e x p.2))).mpr h)
  let T (q : Q) := P (freeze e q.1.1 q.2.1) (freeze e q.1.1 q.2.2)
  have mt : MeasurableSet {q | T q} := m.preimage
    (((continuous_freeze e).measurable.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
      ((continuous_freeze e).measurable.comp (measurable_fst.fst.prodMk measurable_snd.snd)))
  refine (sec ((tr e).eventually (join mt hp))).mono fun p hr => ?_
  obtain ⟨u,hu⟩ := (L.sections hr).exists
  obtain ⟨_,hv⟩ := hu.exists
  change P (freeze e (freeze e p.1 u) (cut e p.1)) (freeze e (freeze e p.1 u) (cut e p.2)) at hv
  rw [(swap_twice e p.1 u).1] at hv
  have t : freeze e (freeze e p.1 u) (cut e p.2) = mix a p.2 p.1 := by
    funext i
    by_cases hi : i.unpair.1 ∈ a <;> simp [mix, freeze, cut, hi]
  rwa [t] at hv

theorem category_canFreeze : CanFreeze category := by
  refine ⟨residual Q, residual_sections, residual_join,
    tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst, ?_⟩
  intro b e
  let t : Q ≃ₜ Q := ⟨⟨exchange e,exchange e,invol e,invol e⟩,exchange_cont e,exchange_cont e⟩
  exact tendsto_residual_of_isOpenMap t.continuous t.isOpenMap

private local instance : AddCommGroup Bool where
  add x y := if x then !y else y
  zero := false
  neg x := x
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  neg_add_cancel := by decide
  add_comm := by decide
  nsmul := @nsmulRec Bool ⟨false⟩ ⟨fun a b => if a then !b else b⟩
  zsmul := @zsmulRec Bool ⟨false⟩ ⟨fun a b => if a then !b else b⟩ ⟨id⟩
    (@nsmulRec Bool ⟨false⟩ ⟨fun a b => if a then !b else b⟩)

theorem haar_canFreeze (μ : Measure Tape) [IsProbabilityMeasure μ]
    (ht : ∀ a : Tape, μ.map (fun x i => if a i then !x i else x i) = μ) :
    CanFreeze (haar μ ht) := by
  let ν := μ.prod μ
  refine ⟨ae (ν.prod ν), ae_ae_of_ae_prod, fun m => (ae_prod_iff_ae_ae m).mpr,
    measurePreserving_fst.quasiMeasurePreserving.tendsto_ae, ?_⟩
  intro b e
  let : IsAddLeftInvariant μ := ⟨ht⟩
  let : IsAddHaarMeasure μ :=
    isAddHaarMeasure_of_isCompact_nonempty_interior μ univ isCompact_univ (by simp)
      (by simp) (by simp)
  have : IsAddHaarMeasure ν := by unfold ν; infer_instance
  have : IsAddHaarMeasure (ν.prod ν) := prod.instIsAddHaarMeasure ν ν
  have zz : freeze e 0 0 = 0 := by
    funext i
    by_cases h : i.unpair.1 ∈ b <;> simp [freeze,h]
  have aa (x y w z : Tape) : freeze e (x + w) (y + z) = freeze e x y + freeze e w z := by
    funext i
    by_cases h : i.unpair.1 ∈ b <;> simp [freeze,h]
  let t : Q →+ Q :=
    { toFun := exchange e
      map_zero' := Prod.ext (Prod.ext zz zz) rfl
      map_add' := fun p q => Prod.ext (Prod.ext (aa _ _ _ _) (aa _ _ _ _)) rfl }
  have hp : MeasurePreserving t (ν.prod ν) (ν.prod ν) :=
    AddMonoidHom.measurePreserving (f := t) (exchange_cont e) (invol e).surjective rfl
  exact hp.quasiMeasurePreserving.tendsto_ae

/-- The maps of rankUnpack and rankPack with their actual product laws. -/
abbrev Rows := ℕ → Tape

def rows : Tape ≃ₜ Rows where
  toFun x n i := x (Nat.pair n i)
  invFun x i := x i.unpair.1 i.unpair.2
  left_inv x := by funext i; simp
  right_inv x := by funext n i; simp
  continuous_toFun := continuous_pi fun _ => continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun i => (continuous_apply i.unpair.2).comp
    (continuous_apply i.unpair.1)

def replace (a : Set ℕ) (x y : Rows) : Rows := fun n => if n ∈ a then y n else x n

theorem rows_mix (a : Set ℕ) (x y : Tape) :
    rows (mix a y x) = replace a (rows x) (rows y) := by
  funext n i
  by_cases hn : n ∈ a <;> simp [rows,mix,replace,hn]

theorem rows_category :
    Filter.map (Prod.map rows rows) category.two = residual (Rows × Rows) := by
  let e := rows.prodCongr rows
  apply le_antisymm (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap)
  intro U h
  have g := (tendsto_residual_of_isOpenMap e.symm.continuous e.symm.isOpenMap).eventually
    (show ∀ᶠ p in residual (Tape × Tape), e p ∈ U from h)
  exact g.mono fun p hp => by rwa [e.apply_symm_apply p] at hp

theorem rows_haar (μ : Measure Tape) [IsProbabilityMeasure μ]
    (ht : ∀ a : Tape, μ.map (fun x i => if a i then !x i else x i) = μ) :
    Filter.map (Prod.map rows rows) (haar μ ht).two =
      ae ((infinitePi (fun _ : ℕ => μ)).prod (infinitePi (fun _ : ℕ => μ))) := by
  let ν := infinitePi (fun _ : ℕ => μ)
  let : IsAddLeftInvariant μ := ⟨ht⟩
  let : IsAddLeftInvariant ν := by
    constructor
    intro x
    have eq : (fun i => μ.map (x i + ·)) = (fun _ : ℕ => μ) := funext fun i => ht (x i)
    have h := infinitePi_map_pi (fun _ : ℕ => μ)
      (f := fun i y => x i + y) (fun _ => measurable_const.add measurable_id)
    rw [eq] at h
    exact h
  let : IsAddHaarMeasure μ :=
    isAddHaarMeasure_of_isCompact_nonempty_interior μ univ isCompact_univ
      (by simp) (by simp) (by simp)
  let : IsAddHaarMeasure ν :=
    isAddHaarMeasure_of_isCompact_nonempty_interior ν univ isCompact_univ
      (by simp) (by simp) (by simp)
  let f : Tape →+ Rows := ⟨⟨rows,rfl⟩,fun _ _ => rfl⟩
  have h : MeasurePreserving rows μ ν :=
    AddMonoidHom.measurePreserving (f := f) rows.continuous rows.surjective (by simp)
  exact ((rows.prodCongr rows).toMeasurableEquiv.map_ae (μ.prod μ)).trans
    (congrArg ae (h.prod h).map_eq)

end
#print axioms rows_mix
#print axioms rows_category
#print axioms rows_haar
#print axioms measurable_freeze
#print axioms freeze_forward
#print axioms unfreeze
#print axioms category_canFreeze
#print axioms haar_canFreeze
end InvariantsUniversality.PrimeExtension.SingleRows

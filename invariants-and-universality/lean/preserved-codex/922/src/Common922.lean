import Transport922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open TypicalConstantSelection (FieldInvariant LightfaceDelta11 Projection fieldRead)

theorem pull_invariant {q : Q} (hq : Condition q) {P : Set (W × X)}
    (hi : FieldInvariant TypicalConstantSelection.F P) :
    FieldInvariant TypicalConstantSelection.F (pull q P) :=
  fun x y h => hi (fill q x) (fill q y)
    ((F_window _ _).mp ((fill_iff hq).mpr ((F_window _ _).mpr h)))

theorem compact_from_labels {q : Q} (hq : Condition q) (hh : JPCube.Hyperarithmetic (mask q))
    {P : Set (W × X)} (hp : LightfaceDelta11 P)
    (hi : FieldInvariant TypicalConstantSelection.F P)
    (hk : ∀ w : W, IsSigmaCompact (Prod.mk w ⁻¹' P))
    (hn : ∀ w : W, (Prod.mk w ⁻¹' P).Nonempty)
    (labels : TypicalConstantSelection.Labels (pull q P)) :
    ∃ a : X, TypicalConstantSelection.Hyperarithmetic a ∧ delta (fun _ y => a = y) ∧
      ∃ s : Q, Condition s ∧ Below s q ∧ JPCube.Hyperarithmetic (mask s) ∧
        (∃ n, GraphCode n (tags s)) ∧ ∀ w ∈ D s, (w,a) ∈ P := by
  obtain ⟨a,hg,ha⟩ := (TypicalConstantSelection.selection_of_labels (pull q P)
    (pull_invariant hq hi) (fun w => hk (fill q w)) (fun w => hn (fill q w)) labels).2.2
  have he := pull_delta hh hp
  refine ⟨a,ha he,refine_typical hq hh (P := fun w y => (w,y) ∈ P) ?_ (ha he) he hg⟩
  intro w v e
  funext y
  exact propext (Set.ext_iff.mp (hi w v ((F_window _ _).mp e)) y)

variable {t : ℕ × S → Prop} {R : Set ℕ} {L : ℕ → Q}

theorem domain_structure (h : coIndex R t) (hc : ∀ i ∈ R, GraphCode i (tags (L i)))
    (hL : Chain L) (g : ∀ i, Condition (L i)) :
    analytic (C R L) ∧ (∀ x y, F x y → x ∈ C R L → y ∈ C R L) ∧
      Condition (lower L) ∧ Ext (lower L) ⊆ C R L ∧
      proj '' N t = C R L ∧ rc (N t) ∧
      delta (E (N t)).r ∧ MeasurableSet {p : X × X | (E (N t)).r p.1 p.2} ∧
      (∀ x y, (E (N t)).r x y → x ∈ N t → y ∈ N t) ∧
      (∀ x ∈ N t, ∀ y ∈ N t, (E (N t)).r x y ↔ F (proj x) (proj y)) ∧
      (∀ x ∉ N t, ∀ y, (E (N t)).r x y ↔ x = y) ∧
      ¬Smooth (Setoid.comap (fun x : N t => x.val) (E (N t))) ∧ ¬Smooth (E (N t)) := by
  have hr := common_rc h
  have he := common_image h hc
  have hb := lower_condition hL g
  have hu : Ext (lower L) ⊆ proj '' N t := by rw [he]; exact common_cube hL g
  exact ⟨common_analytic h hc,fun _ _ => common_sat,hb,common_cube hL g,he,hr,
    effective hr,measurable_field (effective hr),fun _ _ => invariant,
    fun _ hx _ hy => on_domain hx hy,fun _ hx _ => off_domain hx,
    nonsmooth hr hb hu,global_nonsmooth hr hb hu⟩

theorem projected_tests (h : coIndex R t) (hc : ∀ i ∈ R, GraphCode i (tags (L i)))
    {P : X → X → Prop} (hp : delta P)
    (hi : ∀ x y, (E (N t)).r x y → P x = P y) :
    let A := projected (N t) P
    let B := projected (N t) (fun x y => ¬P x y)
    Projection fieldRead A ∧ Projection fieldRead B ∧ Disjoint A B ∧
    FieldInvariant TypicalConstantSelection.F A ∧ FieldInvariant TypicalConstantSelection.F B := by
  have hs : ∀ w u, F w u → w ∈ proj '' N t → u ∈ proj '' N t := by
    rw [common_image h hc]
    exact fun _ _ => common_sat
  exact ⟨projected_an (common_rc h) hp.1,projected_an (common_rc h) hp.2,
    projected_disjoint hi,projected_invariant hs hi,
    projected_invariant hs (fun x y e => by rw [hi x y e])⟩

theorem paste_from_stage (h : coIndex R t) (hc : ∀ i ∈ R, GraphCode i (tags (L i)))
    {P : X → X → Prop} {V : Set (W × X)} (hi : FieldInvariant TypicalConstantSelection.F V)
    (he : ∀ x ∈ N t, ∀ y, (proj x,y) ∈ V ↔ P x y)
    {i : ℕ} (hr : i ∈ R) {a : X} (ha : TypicalConstantSelection.Hyperarithmetic a)
    (hw : ∀ w ∈ Ext (L i), (w,a) ∈ V)
    {s : X → X} (hd : delta (fun x y => s x = y)) (hs : ∀ x, P x (s x)) :
    let f := paste (N t) a s
    delta (fun x y => f x = y) ∧ Measurable f ∧ (∀ x, P x (f x)) ∧
    (∀ x y, (E (N t)).r x y → f x = f y) ∧ ∀ x ∈ N t, f x = a := by
  have d := paste_delta (common_rc h) (point_delta ha) hd
  refine ⟨d,measurable_selector d,paste_spec ?_ hs⟩
  intro x hx
  have hm : proj x ∈ C R L := (common_image h hc) ▸ Set.mem_image_of_mem proj hx
  obtain ⟨w,hv,hf⟩ := saturation.mp (hm i hr)
  apply (he x hx a).mp
  change a ∈ Prod.mk (proj x) ⁻¹' V
  rw [hi _ _ ((F_window _ _).mp hf)]
  exact hw w hv

end IU922

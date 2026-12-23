module
public import EvalBorelCodeExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Set Cardinal Ordinal
noncomputable section

theorem lifted_generated {X Y : Type} {δ : Cardinal.{0}} {D : Set (Set X)}
    {B : Set (Set Y)} (f : X → Y)
    (hF : ∀ s ∈ D, ∃ t, Generated δ B t ∧ f ⁻¹' t = s) {s : Set X}
    (hs : Generated δ D s) : ∃ t, Generated δ B t ∧ f ⁻¹' t = s := by
  obtain ⟨_,he,hc,hu⟩ := generated_is_closed δ B
  refine generated_is_least δ D (fun s => ∃ t, Generated δ B t ∧ f ⁻¹' t = s)
    hF ⟨∅,he,Set.preimage_empty⟩ ?_ ?_ hs
  · rintro s ⟨t,ht,rfl⟩
    exact ⟨tᶜ,hc t ht,Set.preimage_compl⟩
  · intro I hI s hh
    choose t ht hEq using hh
    exact ⟨⋃ i, t i,hu I hI t ht,by simp only [Set.preimage_iUnion,hEq]⟩

def evalIndicator {X : Type} (S : Set X) (x : X) : Bool := decide (x ∈ S)

theorem evalIndicator_true {X : Type} {S : Set X} {x : X} :
    evalIndicator S x = true ↔ x ∈ S := decide_eq_true_iff

theorem small_dictionary_labels {X : Type} {δ : Cardinal.{0}} {D : Set (Set X)}
    (hD : #D ≤ δ) : ∃ q : X → EvalCube δ, ∀ s ∈ D, ∃ i, q ⁻¹' evalBit i = s := by
  obtain ⟨e⟩ := (Cardinal.le_def D (EvalIndex δ)).mp (hD.trans_eq (evalIndex_card δ).symm)
  let b (i : EvalIndex δ) : Set X := {x | ∃ a : D, e a = i ∧ x ∈ a.val}
  refine ⟨fun x i => evalIndicator (b i) x,fun s hs => ⟨e ⟨s,hs⟩,?_⟩⟩
  ext x
  change evalIndicator (b (e ⟨s,hs⟩)) x = true ↔ x ∈ s
  rw [evalIndicator_true]
  constructor
  · rintro ⟨a,ha,hx⟩
    cases e.injective ha
    exact hx
  · exact fun hx => ⟨⟨s,hs⟩,rfl,hx⟩

theorem eval_preimage_dictionary {X : Type} {δ : Cardinal.{0}} (q : X → EvalCube δ) :
    ∃ D : Set (Set X), #D ≤ δ ∧ ∀ t, Generated δ (range evalBit) t → Generated δ D (q ⁻¹' t) := by
  let D := range (fun i => q ⁻¹' evalBit i)
  have hE : (fun U => q ⁻¹' U) '' range evalBit = D := by
    rw [← Set.range_comp]
    rfl
  refine ⟨D,(Cardinal.mk_range_le (f := fun i : EvalIndex δ => q ⁻¹' evalBit i)).trans_eq (evalIndex_card δ),fun t ht => ?_⟩
  obtain ⟨a,ha⟩ := ht
  exact ⟨a,hE ▸ ha.preimage q⟩

def FullSectionwise (δ : Cardinal.{0}) : Prop :=
  ∀ G : EvalCube δ → EvalCube δ → EvalCube δ, ∃ p : EvalCube δ → EvalCode δ,
    ∃ q : EvalCube δ → EvalCube δ, ∀ x y, G x y = evalSectionwise (p x) (q y)

def FullValueReader {X V : Type} (e : X → X → V) : Prop :=
  ∀ G : X → X → V, ∃ p q : X → X, ∀ x y, G x y = e (p x) (q y)

theorem sectionwise_of_small_presentation {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ) (h :
    SmallPresentation δ (EvalCube δ)) : FullSectionwise δ := by
  intro G
  let rows (xi : EvalCube δ × EvalIndex δ) : Set (EvalCube δ) := {y | G xi.1 y xi.2 = true}
  have hK : δ ≤ #(EvalCube δ) := (Cardinal.cantor δ).le.trans_eq (evalCube_card δ).symm
  have hF : #(range rows) ≤ #(EvalCube δ) := by
    apply (Cardinal.mk_range_le (f := rows)).trans
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, evalIndex_card]
    apply (mul_le_mul' (le_refl _) hK).trans_eq
    apply Cardinal.mul_eq_self
    exact hδ.trans hK
  obtain ⟨D,hD,hRows⟩ := h (range rows) hF
  obtain ⟨q,hq⟩ := small_dictionary_labels hD
  have lifts (x : EvalCube δ) (i : EvalIndex δ) :
      ∃ t, Generated δ (range evalBit) t ∧ q ⁻¹' t = rows (x,i) := by
    apply lifted_generated q (fun s hs => ?_) (hRows (rows (x,i)) ⟨(x,i),rfl⟩)
    obtain ⟨j,hj⟩ := hq s hs
    exact ⟨evalBit j,⟨0,.basic ⟨j,rfl⟩⟩,hj⟩
  choose t ht hEq using lifts
  refine ⟨fun x i => ⟨t x i,ht x i⟩,q,fun x y => ?_⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [evalSectionwise_bit]
  change y ∈ rows (x,i) ↔ y ∈ q ⁻¹' t x i
  rw [hEq]

theorem small_presentation_of_sectionwise {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (h : FullSectionwise δ) : SmallPresentation δ (EvalCube δ) := by
  intro F hF
  obtain ⟨e⟩ := (Cardinal.le_def F (EvalCube δ)).mp hF
  let i₀ := (evalIndex_nonempty hδ).some
  let Inc (x : EvalCube δ) : Set (EvalCube δ) := {y | ∃ s : F, e s = x ∧ y ∈ s.val}
  obtain ⟨p,q,hrep⟩ := h (fun x y _ => evalIndicator (Inc x) y)
  obtain ⟨D,hD,hPull⟩ := eval_preimage_dictionary q
  refine ⟨D,hD,fun s hs => ?_⟩
  have hEq : q ⁻¹' (p (e ⟨s,hs⟩) i₀).val = s := by
    ext y
    change q y ∈ (p (e ⟨s,hs⟩) i₀).val ↔ y ∈ s
    rw [← evalSectionwise_bit,← hrep,evalIndicator_true]
    constructor
    · rintro ⟨a,ha,hy⟩
      cases e.injective ha
      exact hy
    · exact fun hy => ⟨⟨s,hs⟩,rfl,hy⟩
  rw [← hEq]
  exact hPull _ (p (e ⟨s,hs⟩) i₀).property

theorem bare_reader_of_sectionwise {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (h : FullSectionwise δ) : ∃ e : EvalCube δ → EvalCube δ → EvalCube δ, FullValueReader e := by
  obtain ⟨embed⟩ := (Cardinal.le_def (EvalCode δ) _).mp
    ((evalCode_card_le hδ).trans_eq (evalCube_card δ).symm)
  let : Nonempty (EvalCode δ) := ⟨fun _ => ⟨∅,⟨0,.empty⟩⟩⟩
  let inv := Function.invFun embed
  have hi : Function.LeftInverse inv embed := Function.leftInverse_invFun embed.injective
  refine ⟨fun x y => evalSectionwise (inv x) y,fun G => ?_⟩
  obtain ⟨p,q,hp⟩ := h G
  exact ⟨embed ∘ p,q,fun x y => (hp x y).trans (by change _ = evalSectionwise (inv (embed (p x))) (q y); rw [hi])⟩

end
end InvariantsUniversality.RankPacking

#print axioms InvariantsUniversality.RankPacking.bare_reader_of_sectionwise

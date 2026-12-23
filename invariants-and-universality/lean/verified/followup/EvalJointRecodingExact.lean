module
public import EvalUnaryLabelsExact
public import WideRankPositiveExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Set Cardinal Ordinal
noncomputable section

theorem rectangle_supports {X Y : Type} {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    {a : Ordinal.{0}} {s : Set (X × Y)} (h : RankedSet δ (RectFamily X Y) a s) :
    ∃ L : Set (Set X), ∃ R : Set (Set Y), #L ≤ δ ∧ #R ≤ δ ∧
      RankedSet δ (Set.image2 Set.prod L R) a s := by
  induction h with
  | basic h =>
    obtain ⟨U,_,V,_,rfl⟩ := h
    refine ⟨{U},{V},?_ ,?_ ,.basic ⟨U,by simp,V,by simp,rfl⟩⟩
    · rw [Cardinal.mk_singleton]
      exact Cardinal.one_le_aleph0.trans hδ
    · rw [Cardinal.mk_singleton]
      exact Cardinal.one_le_aleph0.trans hδ
  | empty => exact ⟨∅,∅,by simp,by simp,.empty⟩
  | compl _ ih =>
    obtain ⟨L,R,hL,hR,t⟩ := ih
    exact ⟨L,R,hL,hR,.compl t⟩
  | @iUnion I _ _ hI _ ih =>
    choose L R hL hR hc using ih
    refine ⟨⋃ i, L i,⋃ i, R i,small_union_card hδ hI _ hL,small_union_card hδ hI _ hR,
      .iUnion hI (fun i => (hc i).mono_generators ?_)⟩
    rintro S ⟨U,hU,V,hV,rfl⟩
    exact ⟨U,mem_iUnion_of_mem i hU,V,mem_iUnion_of_mem i hV,rfl⟩

def FullRectangle (δ : Cardinal.{0}) : Prop :=
  ∀ S : Set (EvalCube δ × EvalCube δ), RectGenerated δ (EvalCube δ) (EvalCube δ) S

def evalJointBits (δ : Cardinal.{0}) : Set (Set (EvalCube δ × EvalCube δ)) :=
  range (fun i => Prod.fst ⁻¹' evalBit i) ∪ range (fun i => Prod.snd ⁻¹' evalBit i)

def evalCoordinate {δ : Cardinal.{0}} (e : EvalCube δ → EvalCube δ → EvalCube δ)
    (i : EvalIndex δ) : Set (EvalCube δ × EvalCube δ) :=
  {z | e z.1 z.2 i = true}

def JointBorelReader (δ : Cardinal.{0}) : Prop :=
  ∃ e : EvalCube δ → EvalCube δ → EvalCube δ,
    FullValueReader e ∧ ∃ a < (Order.succ δ).ord, ∀ i : EvalIndex δ,
      ∃ r ≤ a, RankedSet δ (evalJointBits δ) r (evalCoordinate e i)

theorem small_presentation_of_full_rectangle {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (h : FullRectangle δ) : SmallPresentation δ (EvalCube δ) := by
  intro F hF
  obtain ⟨e⟩ := (Cardinal.le_def F (EvalCube δ)).mp hF
  let S : Set (EvalCube δ × EvalCube δ) := {z | ∃ s : F, e s = z.1 ∧ z.2 ∈ s.val}
  obtain ⟨a,_,D,hD,hRows⟩ := rectangular_rows hδ (h S)
  refine ⟨D,hD,fun s hs => ⟨a,?_⟩⟩
  have hEq : sectionAt S (e ⟨s,hs⟩) = s := by
    ext y
    constructor
    · rintro ⟨b,hb,hy⟩
      cases e.injective hb
      exact hy
    · exact fun hy => ⟨⟨s,hs⟩,rfl,hy⟩
  exact hEq ▸ hRows (e ⟨s,hs⟩)

theorem lift_joint_cylinders {X Y : Type} {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    {L : Set (Set X)} {R : Set (Set Y)} (p : X → EvalCube δ) (q : Y → EvalCube δ)
    (hp : ∀ u ∈ L, ∃ i, p ⁻¹' evalBit i = u)
    (hq : ∀ v ∈ R, ∃ j, q ⁻¹' evalBit j = v)
    (s : Set (X × Y)) (hs : Generated δ (Set.image2 Set.prod L R) s) :
    ∃ T, Generated δ (evalJointBits δ) T ∧ (fun z : X × Y => (p z.1,q z.2)) ⁻¹' T = s := by
  refine lifted_generated _ (fun S hS => ?_) hs
  obtain ⟨u,hu,v,hv,rfl⟩ := hS
  obtain ⟨i,hi⟩ := hp u hu
  obtain ⟨j,hj⟩ := hq v hv
  refine ⟨(Prod.fst ⁻¹' evalBit i) ∩ (Prod.snd ⁻¹' evalBit j),
    generated_inter δ hδ _ ⟨0,.basic (Or.inl ⟨i,rfl⟩)⟩ ⟨0,.basic (Or.inr ⟨j,rfl⟩)⟩,?_⟩
  ext z
  change z.1 ∈ p ⁻¹' evalBit i ∧ z.2 ∈ q ⁻¹' evalBit j ↔ z ∈ u ×ˢ v
  rw [hi,hj]
  rfl

theorem full_rectangle_of_joint_borel {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (h : JointBorelReader δ) : FullRectangle δ := by
  obtain ⟨e,he,_,_,hr⟩ := h
  intro S
  let i₀ := (evalIndex_nonempty hδ).some
  obtain ⟨p,q,hpq⟩ := he (fun x y _ => evalIndicator S (x,y))
  obtain ⟨r,_,ht⟩ := hr i₀
  let f (z : EvalCube δ × EvalCube δ) := (p z.1,q z.2)
  have hEq : f ⁻¹' evalCoordinate e i₀ = S := by
    ext z
    change e (p z.1) (q z.2) i₀ = true ↔ z ∈ S
    rw [← hpq,evalIndicator_true]
  refine ⟨r,hEq ▸ (ht.preimage f).mono_generators ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  rcases ht with (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact ⟨p ⁻¹' evalBit i,mem_univ _,univ,mem_univ _,by
      ext z
      change (p z.1 ∈ evalBit i ∧ True) ↔ p z.1 ∈ evalBit i
      exact ⟨And.left,fun h => ⟨h,trivial⟩⟩⟩
  · exact ⟨univ,mem_univ _,q ⁻¹' evalBit i,mem_univ _,by
      ext z
      change (True ∧ q z.2 ∈ evalBit i) ↔ q z.2 ∈ evalBit i
      exact ⟨And.right,fun h => ⟨trivial,h⟩⟩⟩

theorem joint_borel_of_full_rectangle {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (h : FullRectangle δ) {e : EvalCube δ → EvalCube δ → EvalCube δ} (he : FullValueReader e) :
    JointBorelReader δ := by
  choose a ha using fun i => h (evalCoordinate e i)
  choose L R hL hR hx using fun i => rectangle_supports hδ (ha i)
  have hi : #(EvalIndex δ) ≤ δ := (evalIndex_card δ).le
  obtain ⟨p,hp⟩ := small_dictionary_labels (small_union_card hδ hi L hL)
  obtain ⟨q,hq⟩ := small_dictionary_labels (small_union_card hδ hi R hR)
  have hT (i : EvalIndex δ) : ∃ T, Generated δ (evalJointBits δ) T ∧
      (fun z : EvalCube δ × EvalCube δ => (p z.1,q z.2)) ⁻¹' T = evalCoordinate e i :=
    lift_joint_cylinders hδ p q (fun u hu => hp u (mem_iUnion_of_mem i hu))
      (fun v hv => hq v (mem_iUnion_of_mem i hv)) _ ⟨a i,hx i⟩
  choose T hT hEq using hT
  let F (u v : EvalCube δ) (i : EvalIndex δ) : Bool := evalIndicator (T i) (u,v)
  have hCoord (i : EvalIndex δ) : evalCoordinate F i = T i := by
    ext z
    exact evalIndicator_true
  obtain ⟨b,hb,hUniform⟩ := uniform_over_small_dictionary hδ
    (Cardinal.mk_range_le.trans hi : #(range T) ≤ δ) (fun _ ⟨i,hi⟩ => hi ▸ hT i)
  refine ⟨F,?_,b,hb,fun i => hCoord i ▸ hUniform (T i) ⟨i,rfl⟩⟩
  intro G
  obtain ⟨r,s,hrs⟩ := he G
  refine ⟨p ∘ r,q ∘ s,fun x y => ?_⟩
  rw [hrs]
  funext i
  apply Bool.eq_iff_iff.mpr
  change (r x,s y) ∈ evalCoordinate e i ↔ evalIndicator (T i) (p (r x),q (s y)) = true
  rw [evalIndicator_true, ← hEq i]
  rfl


theorem joint_borel_reader_preimage {δ : Cardinal.{0}}
    {e : EvalCube δ → EvalCube δ → EvalCube δ}
    (h : ∀ i : EvalIndex δ, Generated δ (evalJointBits δ) (evalCoordinate e i)) :
    ∀ t, Generated δ (range evalBit) t →
      Generated δ (evalJointBits δ) ((fun z : EvalCube δ × EvalCube δ => e z.1 z.2) ⁻¹' t) := by
  let B := evalJointBits δ
  obtain ⟨_,he,hc,hu⟩ := generated_is_closed δ B
  refine fun t ht => generated_is_least δ (range evalBit)
    (fun U => Generated δ B ((fun z : EvalCube δ × EvalCube δ => e z.1 z.2) ⁻¹' U))
    (fun U ⟨i,hi⟩ => hi ▸ h i) he (fun U hU => hc _ hU) ?_ ht
  intro I hI U hU
  rw [Set.preimage_iUnion]
  exact hu I hI _ hU

end
end InvariantsUniversality.RankPacking

#print axioms InvariantsUniversality.RankPacking.joint_borel_of_full_rectangle

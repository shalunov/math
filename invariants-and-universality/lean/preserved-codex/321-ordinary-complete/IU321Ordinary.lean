import CanonicalEquivalences
import IU311OrdinalDock
import IU321Padded

/-! Exact ordinary carrier adapter for §3.2.1. The finite canonical-equivalence
construction and the public §3.1.1 ordinal copy are unchanged. -/

open Set Function Topology
open scoped IU321 MeasureTheory

namespace IU321Ordinary

noncomputable section
open Classical

private theorem padded_sum_borel : BorelSpace (Unit ⊕ CE.C) := by
  constructor
  apply le_antisymm
  · intro s hs
    have hl : MeasurableSet ((Sum.inl : Unit → Unit ⊕ CE.C) ⁻¹' s) :=
      hs.preimage measurable_inl
    have hr : MeasurableSet ((Sum.inr : CE.C → Unit ⊕ CE.C) ⁻¹' s) :=
      hs.preimage measurable_inr
    let _ : MeasurableSpace (Unit ⊕ CE.C) := borel _
    let _ : BorelSpace (Unit ⊕ CE.C) := ⟨rfl⟩
    have h₁ : MeasurableSet ((Sum.inl : Unit → Unit ⊕ CE.C) '' ((Sum.inl : Unit → Unit ⊕ CE.C) ⁻¹' s)) :=
      IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.mpr hl
    have h₂ : MeasurableSet ((Sum.inr : CE.C → Unit ⊕ CE.C) '' ((Sum.inr : CE.C → Unit ⊕ CE.C) ⁻¹' s)) :=
      IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.mpr hr
    have hEq : Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) = s := by
      ext z
      cases z <;> simp [Set.image_preimage_eq_inter_range]
    rw [← hEq]
    exact h₁.union h₂
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    exact MeasurableSpace.measurableSet_inf.mpr
      ⟨(hs.preimage continuous_inl).measurableSet,
       (hs.preimage continuous_inr).measurableSet⟩

attribute [local instance] padded_sum_borel

def toSlot : Option CE.C → Unit ⊕ CE.C
  | none => Sum.inl ()
  | some r => Sum.inr r

def ofSlot : (Unit ⊕ CE.C) → Option CE.C :=
  Sum.elim (fun _ => none) some

theorem toSlot_measurable : Measurable toSlot := by
  have h : toSlot = (Sum.elim Sum.inr (fun _ : PUnit => Sum.inl ())) ∘
      Equiv.optionEquivSumPUnit.{0} CE.C := by
    funext x
    cases x <;> rfl
  rw [h]
  exact (Measurable.sumElim measurable_inr measurable_const).comp (comap_measurable _)

theorem ofSlot_measurable : Measurable ofSlot :=
  Measurable.sumElim measurable_const IU321.measurable_some

def toStream (a : IU321.ENum) : CE.Padding.Stream := toSlot ∘ a
def ofStream (a : CE.Padding.Stream) : IU321.ENum := ofSlot ∘ a

theorem toStream_measurable : Measurable toStream :=
  .of_eval fun i => toSlot_measurable.comp (measurable_pi_apply i)

theorem ofStream_measurable : Measurable ofStream :=
  .of_eval fun i => ofSlot_measurable.comp (measurable_pi_apply i)

theorem unpack_toStream (a : IU321.ENum) :
    CE.Padding.unpack (toStream a) = (IU321.denote a).val := by
  ext r
  change (∃ i, toSlot (a i) = Sum.inr r) ↔ ∃ i, a i = some r
  apply exists_congr
  intro i
  cases a i <;> simp [toSlot]

theorem denote_ofStream (a : CE.Padding.Stream) :
    (IU321.denote (ofStream a)).val = CE.Padding.unpack a := by
  ext r
  change (∃ i, ofSlot (a i) = some r) ↔ ∃ i, a i = Sum.inr r
  apply exists_congr
  intro i
  cases a i <;> simp [ofSlot]

theorem hasLift {e : IU321.Xh ↪ IU321.X} (h : IU321.BorelLift e) :
    CE.HasLift e := by
  obtain ⟨L,hL,exactL⟩ := h
  refine ⟨toStream ∘ L ∘ ofStream, ?_, ?_⟩
  · have hw : Measurable (toStream ∘ L ∘ ofStream) :=
      toStream_measurable.comp (hL.comp ofStream_measurable)
    have he : (inferInstance : MeasurableSpace CE.Padding.Stream) = borel CE.Padding.Stream :=
      BorelSpace.measurable_eq
    rw [← he]
    exact hw
  · intro a x hx
    have hd : IU321.denote (ofStream a) = x :=
      Subtype.ext ((denote_ofStream a).trans hx)
    change CE.Padding.unpack (toStream (L (ofStream a))) = (e x).val
    rw [unpack_toStream, exactL, hd]

private theorem block_empty {ι : Type} (s : ι → CE.Small) :
    IU321.block s ∅ = univ := by
  ext i
  simp [IU321.block]

private theorem block_insert {ι : Type} (s : ι → CE.Small) (r : CE.C) (D : Finset CE.C) :
    IU321.block s (insert r D) = IU321.column s r ∩ IU321.block s D := by
  classical
  ext i
  change (∀ x, x ∈ insert r D → i ∈ IU321.column s x) ↔
    (i ∈ IU321.column s r ∧ ∀ x, x ∈ D → i ∈ IU321.column s x)
  constructor
  · intro h
    exact ⟨h r (Finset.mem_insert_self _ _), fun x hx => h x (Finset.mem_insert_of_mem hx)⟩
  · rintro ⟨hr,hD⟩ x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hr
    · exact hD x hx

private theorem block_union {ι : Type} (s : ι → CE.Small) (D E : Finset CE.C) :
    IU321.block s (D ∪ E) = IU321.block s D ∩ IU321.block s E := by
  classical
  ext i
  change (∀ r, r ∈ D ∪ E → i ∈ IU321.column s r) ↔
    (∀ r, r ∈ D → i ∈ IU321.column s r) ∧
    (∀ r, r ∈ E → i ∈ IU321.column s r)
  constructor
  · intro h
    exact ⟨fun r hr => h r (Finset.mem_union.mpr (Or.inl hr)),
           fun r hr => h r (Finset.mem_union.mpr (Or.inr hr))⟩
  · rintro ⟨hD,hE⟩ r hr
    exact (Finset.mem_union.mp hr).elim (hD r) (hE r)

/-- The same actual columns, with the bottom and the empty meet retained. -/
theorem shape_eq {ι : Type} (s : ι → CE.Small) : CE.sh s = IU321.shape s := by
  classical
  ext a
  change (∀ U : Set (Set ι), ∅ ∈ U → univ ∈ U →
     (∀ i j, i ∈ U → j ∈ U → i ∩ j ∈ U) →
     (∀ r, IU321.column s r ∈ U) → a ∈ U) ↔
    a ∈ insert ∅ (range (IU321.block s))
  constructor
  · intro h
    apply h _ (mem_insert _ _)
    · exact Or.inr ⟨∅,block_empty s⟩
    · intro x y hx hy
      rcases mem_insert_iff.mp hx with rfl | ⟨D,rfl⟩
      · simp
      · rcases mem_insert_iff.mp hy with rfl | ⟨E,rfl⟩
        · simp
        · exact Or.inr ⟨D ∪ E,block_union s D E⟩
    · intro r
      exact Or.inr ⟨{r}, by ext i; simp [IU321.block]⟩
  · intro h U h₀ h₁ hM hC
    rcases mem_insert_iff.mp h with rfl | ⟨D,rfl⟩
    · exact h₀
    · clear h
      induction D using Finset.induction_on with
      | empty => rwa [block_empty]
      | insert r D _ ih =>
        rw [block_insert]
        exact hM _ _ (hC r) ih

theorem preserves {e : IU321.Xh ↪ IU321.X} (h : IU321.PreservesShapes e) :
    CE.Preserves e := by
  intro ι hf s
  let _ : Fintype ι := Fintype.ofFinite ι
  let u : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hfin :
      CE.shape (fun j : Fin (Fintype.card ι) => (e (s (u j))).val) =
      CE.shape (fun j : Fin (Fintype.card ι) => (s (u j)).val) := by
    change CE.sh (IU321.forgetX ∘ e ∘ (s ∘ u)) = CE.sh (s ∘ u)
    simp only [shape_eq]
    exact h _ (s ∘ u)
  unfold CE.sh
  calc
    CE.shape (fun i => (CE.forget (e (s i))).val) =
        CE.shape ((fun j : Fin (Fintype.card ι) => (e (s (u j))).val) ∘ u.symm) := by
      simp only [Function.comp_def, Equiv.apply_symm_apply, CE.forget]
    _ = CE.shape ((fun j : Fin (Fintype.card ι) => (s (u j)).val) ∘ u.symm) := by
      rw [CE.shape_reindex, CE.shape_reindex, hfin]
    _ = CE.shape (fun i => (s i).val) := by
      simp only [Function.comp_def, Equiv.apply_symm_apply]


private def ordBit (P : Prop) : Ordinal.{0} := if P then 1 else 0

private theorem ordBit_one (P : Prop) : ordBit P = 1 ↔ P := by
  simp [ordBit, zero_ne_one]

private def liftedRead {m : ℕ} (a : Fin m → IU321.ENum) : CE.Enum (Fin m) :=
  toStream ∘ a

private theorem liftedRead_measurable {m : ℕ} :
    @Measurable _ _ inferInstance (borel (CE.Enum (Fin m))) (@liftedRead m) := by
  have h : Measurable (@liftedRead m) :=
    .of_eval fun i => toStream_measurable.comp (measurable_pi_apply i)
  have hb : BorelSpace (CE.Enum (Fin m)) :=
    @Pi.borelSpace (Fin m) (fun _ => CE.Padding.Stream) inferInstance
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => inferInstance)
  have he := hb.measurable_eq
  rw [← he]
  exact h

private theorem ordBit_borel {m : ℕ} {P : (Fin m → CE.Large) → Prop}
    (hP : CE.BorelTest P) : IU321.OrdinalBorel (fun x : Fin m ↪ IU321.X => ordBit (P x)) := by
  obtain ⟨W,hW,exactW⟩ := hP
  let S : Set (Fin m → IU321.ENum) := liftedRead ⁻¹' W
  have hS : MeasurableSet S := hW.preimage liftedRead_measurable
  have agree {a : Fin m → IU321.ENum} {x : Fin m ↪ IU321.X} (hx : IU321.Presents a x) :
      a ∈ S ↔ P x := by
    apply exactW (liftedRead a) x
    funext i
    exact (unpack_toStream (a i)).trans (hx i)
  refine ⟨?_,fun o => ?_⟩
  · apply (show ({0,1} : Set Ordinal.{0}).Countable from
      Set.countable_insert.mpr (Set.countable_singleton _)).mono
    rintro _ ⟨x,rfl⟩
    by_cases hx : P x <;> simp [ordBit,hx]
  · have hF : {a : Fin m → IU321.ENum | ∃ x : Fin m ↪ IU321.X,
        IU321.Presents a x ∧ ordBit (P x) = o} =
        IU321.Valid m ∩ {a | ordBit (a ∈ S) = o} := by
      ext a
      constructor
      · rintro ⟨x,hx,he⟩
        exact ⟨⟨x,hx⟩, (congrArg ordBit (propext (agree hx))).trans he⟩
      · rintro ⟨⟨x,hx⟩,he⟩
        exact ⟨x,hx, (congrArg ordBit (propext (agree hx))).symm.trans he⟩
    rw [hF]
    apply (IU321.measurableSet_valid m).inter
    have hQ : {a | ordBit (a ∈ S) = o} =
        (S ∩ { _a | (1 : Ordinal.{0}) = o}) ∪ (Sᶜ ∩ { _a | (0 : Ordinal.{0}) = o}) := by
      ext a
      by_cases ha : a ∈ S <;> simp [ordBit,ha]
    rw [hQ]
    exact (hS.inter (Measurable.setOf measurable_const)).union
      (hS.compl.inter (Measurable.setOf measurable_const))

/-- The missing ordinary input, with one actual Borel-lifted copy for all tests. -/
theorem colorCopy : CE.ColorCopy := by
  intro I _ n _ P hP
  obtain ⟨e,hL,hShape,hOrd⟩ := IU311OrdinalDock.ordinalCopy n
    (fun i x => ordBit (P i x)) (fun i => ordBit_borel (hP i))
  refine ⟨e, ⟨e.injective,preserves hShape,hasLift hL⟩, ?_⟩
  intro i x y hx hy hs
  let xx : Fin (n i) ↪ IU321.Xh := ⟨x,hx⟩
  let yy : Fin (n i) ↪ IU321.Xh := ⟨y,hy⟩
  have h : IU321.shape xx = IU321.shape yy := by
    rw [← shape_eq, ← shape_eq]
    exact hs
  have he := hOrd i xx yy h
  change ordBit (P i (e ∘ x)) = ordBit (P i (e ∘ y)) at he
  rw [← ordBit_one (P i (e ∘ x)), ← ordBit_one (P i (e ∘ y)), he]

variable {Tag : Type} {Y : Type*} {arity : Tag → ℕ}

/-- The whole ordinary same-copy classification; the old finite meet and
permitted-isomorphism construction is only consumed, not repeated. -/
theorem printed_eqcanon_3_2_1_ZFC [Countable Tag] {f : CE.Family arity Y}
    (hf : CE.BorelMixed f) : ∃ e, CE.IsCopy e ∧ ∃ G : CE.System Tag, CE.Classifies G f e :=
  CE.eqcanon_of_colorCopy colorCopy hf

#print axioms printed_eqcanon_3_2_1_ZFC

universe v

/-- All ordinary assertion and converse clauses of the printed canonical-equivalence result. -/
structure PrintedOrdinary : Prop where
  classify : ∀ (T : Type) (Z : Type v) (a : T → ℕ) [Countable T]
    (f : CE.Family a Z), CE.BorelMixed f →
    ∃ e, CE.IsCopy e ∧ ∃ G : CE.System T, CE.Classifies G f e
  realize : ∀ (T : Type) (G : CE.System T) (a : T → ℕ),
    ∃ f : CE.Family a (Quotient G.setoid), CE.BorelMixed f ∧
       (∀ e, CE.IsCopy e → CE.Classifies G f e) ∧
       ∃ e, CE.IsCopy e ∧ CE.Classifies G f e
  observable : ∀ (T : Type) (G : CE.System T) (A : CE.Shape T),
    ∃ d : (G.M A).Q → A.E, ∀ x y : CE.X A, G.matchOn x y ↔
      ∃ s : (G.M A).Iso (G.M A), G.allow s ∧ ∀ v,
        (⋂ i ∈ (d v).val, x.row i) = (⋂ i ∈ (d (s.e v)).val, y.row i)
  finitely_many : ∀ (T : Type) (t : T) (n : ℕ),
    (Set.range fun G : CE.System T => fun x y : Fin n → CE.Small =>
      G.matchOn (CE.input t x) (CE.input t y)).Finite

theorem ordinary_canonical_3_2_1 : PrintedOrdinary.{v} where
  classify := fun _ _ _ _ _ h => printed_eqcanon_3_2_1_ZFC h
  realize := fun _ G a => CE.possible G a
  observable := fun _ G A => G.symmetry A
  finitely_many := fun _ t n => CE.finite_tuple_rules t n

#print axioms ordinary_canonical_3_2_1
#print axioms CE.System.intersections
#print axioms CE.System.symmetry



private def decodeRows {ι : Type} (z : CE.Enum ι) (i : ι) : IU321.ENum :=
  ofStream (z i)

private theorem decodeRows_exact {ι : Type} {z : CE.Enum ι} {x : ι → CE.Large}
    (hz : CE.readRows z = fun i => (x i).val) (i : ι) :
    (IU321.denote (decodeRows z i)).val = (x i).val :=
  (denote_ofStream (z i)).trans (congrFun hz i)

private theorem decode_valid_iff {m : ℕ} {z : CE.Enum (Fin m)} {x : Fin m → CE.Large}
    (hz : CE.readRows z = fun i => (x i).val) :
    decodeRows z ∈ IU321.Valid m ↔ Injective x := by
  constructor
  · rintro ⟨p,hp⟩ i j he
    exact p.injective (Subtype.ext ((hp i).symm.trans ((decodeRows_exact hz i).trans
      ((congrArg Subtype.val he).trans ((decodeRows_exact hz j).symm.trans (hp j))))))
  · intro hx
    exact ⟨⟨x,hx⟩, decodeRows_exact hz⟩

private def splitDecode {m n : ℕ} (z : CE.Enum (Fin m ⊕ Fin n)) :
    (Fin m → IU321.ENum) × (Fin n → IU321.ENum) :=
  (decodeRows (z ∘ Sum.inl), decodeRows (z ∘ Sum.inr))

private theorem splitDecode_measurable {m n : ℕ} :
    @Measurable _ _ (borel (CE.Enum (Fin m ⊕ Fin n))) inferInstance (@splitDecode m n) := by
  have hl : Measurable (fun z : CE.Enum (Fin m ⊕ Fin n) => decodeRows (z ∘ Sum.inl)) :=
    .of_eval fun i => ofStream_measurable.comp (measurable_pi_apply (Sum.inl i))
  have hr : Measurable (fun z : CE.Enum (Fin m ⊕ Fin n) => decodeRows (z ∘ Sum.inr)) :=
    .of_eval fun i => ofStream_measurable.comp (measurable_pi_apply (Sum.inr i))
  have hh : Measurable (@splitDecode m n) := hl.prodMk hr
  have hb : BorelSpace (CE.Enum (Fin m ⊕ Fin n)) :=
    @Pi.borelSpace (Fin m ⊕ Fin n) (fun _ => CE.Padding.Stream) inferInstance
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => inferInstance)
  have he := hb.measurable_eq
  rw [← he]
  exact hh

private theorem presents_unique {m : ℕ} {a : Fin m → IU321.ENum} {x y : Fin m ↪ IU321.X}
    (hx : IU321.Presents a x) (hy : IU321.Presents a y) : x = y :=
  Embedding.ext fun i => Subtype.ext ((hx i).symm.trans (hy i))

/-- The ordinary total extension assigns the same distinguished blank to
repeated arguments. It adds no points or assumptions on the intended domain. -/
def distinctExtension (f : ∀ t : Tag, (Fin (arity t) ↪ IU321.X) → Y) :
    CE.Family arity (Option Y) :=
  fun t x => if h : Injective x then some (f t ⟨x,h⟩) else none

theorem distinctExtension_borel {f : ∀ t : Tag, (Fin (arity t) ↪ IU321.X) → Y}
    (hf : IU321.MixedBorel arity f) : CE.BorelMixed (distinctExtension f) := by
  intro t u
  let B : Set ((Fin (arity t) → IU321.ENum) × (Fin (arity u) → IU321.ENum)) :=
    IU321.equalArrays arity f t u ∪ (IU321.Valid (arity t))ᶜ ×ˢ (IU321.Valid (arity u))ᶜ
  have hB : MeasurableSet B :=
    (hf t u).union (((IU321.measurableSet_valid _).compl).prod
      (IU321.measurableSet_valid _).compl)
  refine ⟨splitDecode ⁻¹' B, hB.preimage splitDecode_measurable, ?_⟩
  intro z x hx
  have hL : CE.readRows (z ∘ Sum.inl) = fun i => ((x ∘ Sum.inl) i).val :=
    funext fun i => congrFun hx (Sum.inl i)
  have hR : CE.readRows (z ∘ Sum.inr) = fun i => ((x ∘ Sum.inr) i).val :=
    funext fun i => congrFun hx (Sum.inr i)
  let q := splitDecode z
  have vl : q.1 ∈ IU321.Valid (arity t) ↔ Injective (x ∘ Sum.inl) := decode_valid_iff hL
  have vr : q.2 ∈ IU321.Valid (arity u) ↔ Injective (x ∘ Sum.inr) := decode_valid_iff hR
  have notl (hl : ¬ Injective (x ∘ Sum.inl)) : q ∉ IU321.equalArrays arity f t u :=
    fun ⟨a,_,ha,_,_⟩ => hl (vl.mp ⟨a,ha⟩)
  have notr (hr : ¬ Injective (x ∘ Sum.inr)) : q ∉ IU321.equalArrays arity f t u :=
    fun ⟨_,b,_,hb,_⟩ => hr (vr.mp ⟨b,hb⟩)
  change q ∈ B ↔ distinctExtension f t (x ∘ Sum.inl) = distinctExtension f u (x ∘ Sum.inr)
  by_cases hl : Injective (x ∘ Sum.inl) <;> by_cases hr : Injective (x ∘ Sum.inr)
  · have pL : IU321.Presents q.1 ⟨x ∘ Sum.inl,hl⟩ := decodeRows_exact hL
    have pR : IU321.Presents q.2 ⟨x ∘ Sum.inr,hr⟩ := decodeRows_exact hR
    have hqq : q ∈ IU321.equalArrays arity f t u ↔
        f t ⟨x ∘ Sum.inl,hl⟩ = f u ⟨x ∘ Sum.inr,hr⟩ := by
      constructor
      · rintro ⟨a,b,ha,hb,he⟩
        rwa [presents_unique ha pL, presents_unique hb pR] at he
      · exact fun he => ⟨_,_,pL,pR,he⟩
    simp [B, distinctExtension, hl, hr, vl, hqq]
  · simp [B, distinctExtension, hl, hr, vl, notr hr]
  · simp [B, distinctExtension, hl, hr, vr, notl hl]
  · simp [B, distinctExtension, hl, hr, vl, vr]

/-- The literal distinct-argument ordinary statement, without assuming the inputs are
already extended to repetitions. All mixed comparisons still use one copy. -/
theorem printed_distinct_eqcanon_3_2_1_ZFC [Countable Tag]
    {f : ∀ t : Tag, (Fin (arity t) ↪ IU321.X) → Y} (hf : IU321.MixedBorel arity f) :
    ∃ e : CE.Small ↪ CE.Large, CE.IsCopy e ∧ ∃ G : CE.System Tag,
      ∀ t u (x : Fin (arity t) ↪ CE.Small) (y : Fin (arity u) ↪ CE.Small),
       f t (x.trans e) = f u (y.trans e) ↔ G.matchOn (CE.input t x) (CE.input u y) := by
  obtain ⟨e,hE,G,hG⟩ := printed_eqcanon_3_2_1_ZFC (distinctExtension_borel hf)
  refine ⟨⟨e,hE.1⟩,hE,G,?_⟩
  intro t u x y
  have hx : Injective (e ∘ x) := hE.1.comp x.injective
  have hy : Injective (e ∘ y) := hE.1.comp y.injective
  have hh := hG t u x y
  have eqx : x.trans (⟨e,hE.1⟩ : CE.Small ↪ CE.Large) = ⟨e ∘ x,hx⟩ :=
    Embedding.ext fun _ => rfl
  have eqy : y.trans (⟨e,hE.1⟩ : CE.Small ↪ CE.Large) = ⟨e ∘ y,hy⟩ :=
    Embedding.ext fun _ => rfl
  rw [eqx,eqy]
  simpa only [distinctExtension, dite_eq_left hx, dite_eq_left hy, Option.some.injEq] using hh

#print axioms distinctExtension_borel
#print axioms printed_distinct_eqcanon_3_2_1_ZFC


private def joinEncode {m n : ℕ} (a : (Fin m → IU321.ENum) × (Fin n → IU321.ENum)) :
    CE.Enum (Fin m ⊕ Fin n) :=
  Sum.elim (toStream ∘ a.1) (toStream ∘ a.2)

private theorem joinEncode_measurable {m n : ℕ} :
    @Measurable _ _ inferInstance (borel (CE.Enum (Fin m ⊕ Fin n))) (@joinEncode m n) := by
  have hm : Measurable (@joinEncode m n) := by
    apply Measurable.of_eval
    rintro (i | j)
    · exact toStream_measurable.comp ((measurable_pi_apply i).comp measurable_fst)
    · exact toStream_measurable.comp ((measurable_pi_apply j).comp measurable_snd)
  have hb : BorelSpace (CE.Enum (Fin m ⊕ Fin n)) :=
    @Pi.borelSpace (Fin m ⊕ Fin n) (fun _ => CE.Padding.Stream) inferInstance
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => inferInstance)
  have he := hb.measurable_eq
  rw [← he]
  exact hm

theorem restrict_borel {f : CE.Family arity Y} (hf : CE.BorelMixed f) :
    IU321.MixedBorel arity (fun i x => f i x) := by
  intro t u
  obtain ⟨W,hW,exactW⟩ := hf t u
  have he : IU321.equalArrays arity (fun i x => f i x) t u =
      (IU321.Valid (arity t) ×ˢ IU321.Valid (arity u)) ∩ joinEncode ⁻¹' W := by
    ext a
    have ht {x : Fin (arity t) ↪ IU321.X} {y : Fin (arity u) ↪ IU321.X}
        (hx : IU321.Presents a.1 x) (hy : IU321.Presents a.2 y) :
        joinEncode a ∈ W ↔ f t x = f u y := by
      have E : CE.readRows (joinEncode a) =
          (fun i => (Sum.elim x y i : CE.Large).val) := by
        funext i
        cases i with
        | inl j => exact (unpack_toStream (a.1 j)).trans (hx j)
        | inr j => exact (unpack_toStream (a.2 j)).trans (hy j)
      exact exactW (joinEncode a) (Sum.elim x y) E
    constructor
    · rintro ⟨x,y,hx,hy,h⟩
      exact ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,(ht hx hy).mpr h⟩
    · rintro ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,h⟩
      exact ⟨x,y,hx,hy,(ht hx hy).mp h⟩
  rw [he]
  exact ((IU321.measurableSet_valid _).prod (IU321.measurableSet_valid _)).inter
    (hW.preimage joinEncode_measurable)

/-- Every legal rule is realized even if only injective arguments are admitted. -/
theorem printed_distinct_converse_3_2_1 (G : CE.System Tag) (a : Tag → ℕ) :
    ∃ f : ∀ t, (Fin (a t) ↪ IU321.X) → Quotient G.setoid, IU321.MixedBorel a f ∧
      ∀ (e : CE.Small ↪ CE.Large), CE.IsCopy e →
        ∀ t u (x : Fin (a t) ↪ CE.Small) (y : Fin (a u) ↪ CE.Small),
          f t (x.trans e) = f u (y.trans e) ↔ G.matchOn (CE.input t x) (CE.input u y) := by
  obtain ⟨f,hf,h,_⟩ := CE.possible G a
  exact ⟨fun i x => f i x, restrict_borel hf,
    fun e he t u x y => h e he t u x y⟩

theorem printed_distinct_finiteness_3_2_1 (t : Tag) (m : ℕ) :
    (Set.range fun G : CE.System Tag => fun x y : Fin m ↪ CE.Small =>
      G.matchOn (CE.input t x) (CE.input t y)).Finite := by
  refine ((CE.finite_tuple_rules t m).image
    (fun F (x y : Fin m ↪ CE.Small) => F x y)).subset ?_
  rintro _ ⟨G,rfl⟩
  exact ⟨_,⟨G,rfl⟩,rfl⟩

#print axioms restrict_borel
#print axioms printed_distinct_converse_3_2_1
#print axioms printed_distinct_finiteness_3_2_1

end

end IU321Ordinary

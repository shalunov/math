import IUMarkedFreezeTheorem947SpectrumStock

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory TopologicalSpace
open JPCube (Cantor ColumnInfinite exists_cube_of_nonmeagre cube)
open scoped Topology

def tapeHomeo : Matrix ≃ₜ Cantor where
  toEquiv := {
    toFun := CubeTrace.flatten
    invFun := fun x j d => x (Nat.pair j d)
    left_inv := by intro x; funext j d; simp [CubeTrace.flatten]
    right_inv := by intro x; funext i; simp [CubeTrace.flatten] }
  continuous_toFun := CubeTrace.continuous_flatten
  continuous_invFun := continuous_pi fun j => continuous_pi fun d => continuous_apply (Nat.pair j d)

noncomputable def slotPaste (a : Cantor) (e : ℕ ↪ ℕ) (x : Cantor) : Cantor :=
  Function.extend e x a

theorem continuous_slotPaste (a : Cantor) (e : ℕ ↪ ℕ) :
    Continuous (slotPaste a e) := by
  classical
  apply continuous_pi
  intro j
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    simpa only [slotPaste,e.injective.extend_apply] using
      (continuous_apply i : Continuous (fun x : Cantor => x i))
  · simpa only [slotPaste,Function.extend_apply' _ _ _ h] using
      (continuous_const : Continuous (fun _ : Cantor => a j))

theorem slotPaste_injective (a : Cantor) (e : ℕ ↪ ℕ) : Injective (slotPaste a e) := by
  intro x y h
  funext i
  simpa only [slotPaste,e.injective.extend_apply] using congrFun h (e i)

theorem slotPaste_eZero (a : Cantor) (e : ℕ ↪ ℕ) (x y : Cantor) :
    CubeTrace.E0 x y ↔ CubeTrace.E0 (slotPaste a e x) (slotPaste a e y) := by
  classical
  have hE : {j | slotPaste a e x j ≠ slotPaste a e y j} = e '' {i | x i ≠ y i} := by
    ext j
    constructor
    · intro h
      by_cases he : ∃ i, e i = j
      · obtain ⟨i,rfl⟩ := he
        exact ⟨i,by simpa only [mem_ofPred_eq,slotPaste,e.injective.extend_apply] using h,rfl⟩
      · have hx : slotPaste a e x j = a j := Function.extend_apply' _ _ _ he
        have hy : slotPaste a e y j = a j := Function.extend_apply' _ _ _ he
        exact (h (hx.trans hy.symm)).elim
    · rintro ⟨i,hi,rfl⟩
      simpa only [mem_ofPred_eq,slotPaste,e.injective.extend_apply] using hi
  change {i | x i ≠ y i}.Finite ↔ {j | slotPaste a e x j ≠ slotPaste a e y j}.Finite
  rw [hE]
  exact (finite_image_iff e.injective.injOn).symm

/-- A single nonmeager grid carrier preserves both possible literal row comparisons. -/
theorem grid_copies_nonmeagre (A : Set Matrix) (hA : MeasurableSet A) (hAn : ¬ IsMeagre A) :
    ∃ v : ℕ → Cantor → Cantor, (∀ j, Continuous (v j)) ∧
      (∀ x : Matrix, (fun j => v j (x j)) ∈ A) ∧
      (∀ j x y, v j x = v j y ↔ x = y) ∧
      ∀ j x y, CubeTrace.E0 (v j x) (v j y) ↔ CubeTrace.E0 x y := by
  let B := tapeHomeo.symm ⁻¹' A
  have hB : MeasurableSet B := hA.preimage tapeHomeo.symm.continuous.measurable
  have hBn : ¬ IsMeagre B := fun h => hAn ((isMeagre_preimage_homeo_iff tapeHomeo.symm A).mp h)
  let col : ℕ → ℕ := fun s => (Nat.unpair s).1
  have hc : ColumnInfinite col := by
    intro j
    exact (Set.infinite_range_of_injective (fun m n h => (Nat.pair_eq_pair.mp h).2 :
      Injective (Nat.pair j))).mono (by rintro _ ⟨m,rfl⟩; simp [col])
  obtain ⟨a,F,hF,hSub⟩ := exists_cube_of_nonmeagre hc hB hBn
  let R (j : ℕ) := F ∩ col ⁻¹' {j}
  let emb (j : ℕ) : ℕ ↪ R j :=
    @Infinite.natEmbedding _ (hF j).to_subtype
  have hp (j i : ℕ) : Nat.pair j (Nat.unpair (emb j i).val).2 = (emb j i).val := by
    have he : (Nat.unpair (emb j i).val).1 = j := (emb j i).property.2
    exact (congrArg (fun q => Nat.pair q (Nat.unpair (emb j i).val).2) he.symm).trans
      (Nat.pair_unpair (emb j i).val)
  let r (j : ℕ) : ℕ ↪ ℕ :=
    ⟨fun i => (Nat.unpair (emb j i).val).2,fun i i' h => (emb j).injective
      (Subtype.ext ((hp j i).symm.trans ((congrArg (Nat.pair j) h).trans (hp j i'))))⟩
  let v (j : ℕ) := slotPaste (tapeHomeo.symm a j) (r j)
  refine ⟨v,fun j => continuous_slotPaste _ _, ?_, fun j x y => (slotPaste_injective _ _).eq_iff,
    fun j x y => (slotPaste_eZero _ _ x y).symm⟩
  intro x
  let q : Matrix := fun j => v j (x j)
  have hCube : tapeHomeo q ∈ cube a F := by
    intro s hs
    let j := (Nat.unpair s).1
    let d := (Nat.unpair s).2
    have hNot : ¬ ∃ i, r j i = d := by
      rintro ⟨i,hi⟩
      apply hs
      have he : (emb j i).val ∈ F := (emb j i).property.1
      have hs' : (emb j i).val = s := (hp j i).symm.trans
        ((congrArg (Nat.pair j) hi).trans (Nat.pair_unpair s))
      exact hs' ▸ he
    change slotPaste (tapeHomeo.symm a j) (r j) (x j) d = a s
    exact (Function.extend_apply' (x j) (tapeHomeo.symm a j) d hNot).trans
      (congrArg a (Nat.pair_unpair s))
  have hMem : tapeHomeo q ∈ B := hSub hCube
  simpa only [B,mem_preimage,Homeomorph.symm_apply_apply] using hMem

theorem eOne_restrict_nonmeagre (A : Set Matrix) (hA : MeasurableSet A) (hn : ¬ IsMeagre A) :
    ∃ f : Matrix → Matrix, Continuous f ∧ range f ⊆ A ∧ ∀ x y, EOne x y ↔ EOne (f x) (f y) := by
  obtain ⟨v,hv,hVA,hVE,_⟩ := grid_copies_nonmeagre A hA hn
  let f (x : Matrix) j := v j (x j)
  exact ⟨f,continuous_pi fun j => (hv j).comp (continuous_apply j),
    by rintro _ ⟨x,rfl⟩; exact hVA x,
    fun _ _ => exists_congr fun _ => forall_congr' fun j => imp_congr_right fun _ => (hVE j _ _).symm⟩

theorem eThree_restrict_nonmeagre (A : Set Matrix) (hA : MeasurableSet A) (hn : ¬ IsMeagre A) :
    ∃ f : Matrix → Matrix, Continuous f ∧ range f ⊆ A ∧
      ∀ x y, CubeTrace.E3 x y ↔ CubeTrace.E3 (f x) (f y) := by
  obtain ⟨v,hv,hVA,_,hV3⟩ := grid_copies_nonmeagre A hA hn
  let f (x : Matrix) j := v j (x j)
  exact ⟨f,continuous_pi fun j => (hv j).comp (continuous_apply j),
    by rintro _ ⟨x,rfl⟩; exact hVA x, fun _ _ => forall_congr' fun j => (hV3 j _ _).symm⟩

#print axioms grid_copies_nonmeagre
end InvariantsUniversality.MarkedFreeze

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory
open JPCube (Cantor)
open MarkedRoster (Row R Base T HeadT headMarked)
open scoped Topology

def slots : ℕ ≃ (ℕ × Fin 2) ⊕ PUnit.{1} :=
  Equiv.natEquivNatSumPUnit.trans ((Nat.divModEquiv 2).sumCongr (.refl _))

def selectorPerm (x : Cantor) : Equiv.Perm (ℕ × Fin 2) where
  toFun p := (p.1, if x p.1 = true then Equiv.swap 0 1 p.2 else p.2)
  invFun p := (p.1, if x p.1 = true then Equiv.swap 0 1 p.2 else p.2)
  left_inv := by
    intro p
    by_cases h : x p.1 = true <;> simp [h]
  right_inv := by
    intro p
    by_cases h : x p.1 = true <;> simp [h]

def protectedPerm (x : Cantor) : Equiv.Perm ℕ :=
  slots.trans (((selectorPerm x).sumCongr (.refl _)).trans slots.symm)

noncomputable def protectedRow (x : Cantor) : Row :=
  MarkedRoster.rowPermHomeo (protectedPerm x) (defaultBase 0)

theorem protectedRow_measurable : Measurable protectedRow := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro j
  rcases j with _ | j
  · exact (measurable_const : Measurable (fun _ : Cantor => (defaultBase 0).val 0))
  · let F (b : Bool) : Cantor := (defaultBase 0).val
      (slots.symm (Sum.inl (j/2,
        if b = true then Equiv.swap 0 1 (Fin.ofNat 2 j) else Fin.ofNat 2 j)))
    exact (measurable_of_countable F).comp (measurable_pi_apply (j/2))

theorem protectedRow_same_head (x y : Cantor) :
    (protectedRow x).val 0 = (protectedRow y).val 0 := rfl

theorem protectedRow_exact (x y : Cantor) :
    R (protectedRow x) (protectedRow y) ↔ CubeTrace.E0 x y := by
  have hRange : range (protectedRow x).val = range (protectedRow y).val := by
    change range ((defaultBase 0).val ∘ protectedPerm x) =
      range ((defaultBase 0).val ∘ protectedPerm y)
    rw [range_comp,range_comp,(protectedPerm x).surjective.range_eq,
      (protectedPerm y).surjective.range_eq]
  change (range (protectedRow x).val = range (protectedRow y).val ∧
    MarkedRoster.eventuallyEqual (protectedRow x).val (protectedRow y).val) ↔ CubeTrace.E0 x y
  rw [(CubeTrace.e0_iff_eventual _ _), and_iff_right hRange]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,fun j hj => ?_⟩
    have he := (defaultBase 0).property (hn (2*j+1) (by omega))
    have hs : slots (2*j+1) = Sum.inl (j,0) := by
      change Sum.inl ((2*j)/2,Fin.ofNat 2 (2*j)) = Sum.inl (j,0)
      congr 1
      apply Prod.ext
      · omega
      · apply Fin.ext
        simp only [Fin.val_ofNat, Fin.val_zero]
        omega
    have h : (if x j = true then Equiv.swap (0 : Fin 2) 1 0 else 0) =
        (if y j = true then Equiv.swap (0 : Fin 2) 1 0 else 0) := by
      have h' := congrArg slots he
      simp only [protectedPerm,Equiv.trans_apply,Equiv.apply_symm_apply,hs] at h'
      change (Sum.inl (j, if x j = true then Equiv.swap (0 : Fin 2) 1 0 else 0) :
        (ℕ × Fin 2) ⊕ PUnit.{1}) =
        Sum.inl (j, if y j = true then Equiv.swap (0 : Fin 2) 1 0 else 0) at h'
      exact congrArg Prod.snd (Sum.inl.inj h')
    by_cases hx : x j = true <;> by_cases hy : y j = true <;> simp_all
  · rintro ⟨n,hn⟩
    refine ⟨2*n+1,fun j hj => ?_⟩
    have hj0 : j ≠ 0 := by omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hs : x (k/2) = y (k/2) := hn (k/2) (by omega)
    exact congrArg (defaultBase 0).val (by
      change slots.symm (Sum.inl (k/2, if x (k/2) = true then
        Equiv.swap 0 1 (Fin.ofNat 2 k) else Fin.ofNat 2 k)) =
        slots.symm (Sum.inl (k/2, if y (k/2) = true then
        Equiv.swap 0 1 (Fin.ofNat 2 k) else Fin.ofNat 2 k))
      rw [hs])

theorem eThree_to_headMarked : BorelRed CubeTrace.E3 HeadT.r := by
  let p (x : Matrix) (i : ℕ) := protectedRow (x i)
  refine ⟨p,measurable_pi_iff.mpr fun i => protectedRow_measurable.comp (measurable_pi_apply i),?_⟩
  intro x y
  change CubeTrace.E3 x y ↔
    (∀ i, R (p x i) (p y i)) ∧ MarkedRoster.eventuallyEqual
      (fun i => (p x i).val 0) (fun i => (p y i).val 0)
  exact ⟨fun h => ⟨fun i => (protectedRow_exact _ _).mpr (h i),
      0,fun i _ => protectedRow_same_head _ _⟩,
    fun h i => (protectedRow_exact _ _).mp (h.1 i)⟩

#print axioms eThree_to_headMarked
end InvariantsUniversality.MarkedFreeze

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory
open JPCube (Cantor)
open MarkedRoster (Base Marked T HeadT headMarked)
open scoped Topology

def RelSum {X Y : Type*} (R : X → X → Prop) (S : Y → Y → Prop) :
    X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inl y => R x y
  | .inr x, .inr y => S x y
  | _, _ => False

def RelProd {X Y : Type*} (R : X → X → Prop) (S : Y → Y → Prop)
    (x y : X × Y) : Prop := R x.1 y.1 ∧ S x.2 y.2

def Drel := RelSum EOne T.r
def Lrel := RelSum EOne CubeTrace.E3

theorem BorelRed.trans {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {R : X → X → Prop} {S : Y → Y → Prop} {T' : Z → Z → Prop}
    (f : BorelRed R S) (g : BorelRed S T') : BorelRed R T' := by
  rcases f with ⟨v,hv,hr⟩
  rcases g with ⟨u,hu,hs⟩
  exact ⟨u ∘ v,hu.comp hv,fun x y => (hr x y).trans (hs _ _)⟩

def pickLeft {X Y : Type*} (a : X) : X ⊕ Y → X
  | .inl x => x
  | .inr _ => a

def pickRight {X Y : Type*} (b : Y) : X ⊕ Y → Y
  | .inl _ => b
  | .inr y => y

theorem pickLeft_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (a : X) :
    Measurable (pickLeft (Y := Y) a) :=
  (measurable_id.sumElim measurable_const)

theorem pickRight_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (b : Y) :
    Measurable (pickRight (X := X) b) :=
  (measurable_const.sumElim measurable_id)

theorem some_tag_nonmeagre {Z X Y : Type*} [TopologicalSpace Z] [BaireSpace Z] [Nonempty Z]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y] {f : Z → X ⊕ Y} (hf : Measurable f) :
    ∃ A : Set Z, MeasurableSet A ∧ ¬ IsMeagre A ∧
      (A ⊆ f ⁻¹' range Sum.inl ∨ A ⊆ f ⁻¹' range Sum.inr) := by
  let A := f ⁻¹' range Sum.inl
  let B := f ⁻¹' range Sum.inr
  have hA : MeasurableSet A := hf measurableSet_range_inl
  have hB : MeasurableSet B := hf measurableSet_range_inr
  by_cases h : IsMeagre A
  · refine ⟨B,hB,?_ ,Or.inr Subset.rfl⟩
    intro hm
    have he : A ∪ B = univ := by
      ext z
      simp [A,B,← preimage_union]
    exact not_isMeagre_of_mem_residual (univ_mem : (univ : Set Z) ∈ residual Z) (he ▸ h.union hm)
  · exact ⟨A,hA,h,Or.inl Subset.rfl⟩

theorem reduction_on_left_tag {Z W X Y : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace Y] (x₀ : X)
    {P : W → W → Prop} {Q : Z → Z → Prop} {R : X → X → Prop} {S : Y → Y → Prop}
    {f : Z → X ⊕ Y} (hf : Measurable f) (hF : ∀ x y, Q x y ↔ RelSum R S (f x) (f y))
    {A : Set Z} (ha : A ⊆ f ⁻¹' range Sum.inl)
    {g : W → Z} (hg : Measurable g) (hga : range g ⊆ A) (hG : ∀ x y, P x y ↔ Q (g x) (g y)) :
    BorelRed P R := by
  refine ⟨pickLeft x₀ ∘ f ∘ g,(pickLeft_measurable x₀).comp (hf.comp hg),?_⟩
  intro x y
  have h : P x y ↔ RelSum R S (f (g x)) (f (g y)) := (hG x y).trans (hF _ _)
  obtain ⟨u,hu⟩ := ha (hga (mem_range_self x))
  obtain ⟨v,hv⟩ := ha (hga (mem_range_self y))
  change Sum.inl u = f (g x) at hu
  change Sum.inl v = f (g y) at hv
  simpa only [← hu,← hv,Function.comp_def,RelSum,pickLeft] using h

theorem reduction_on_right_tag {Z W X Y : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace Y] (y₀ : Y)
    {P : W → W → Prop} {Q : Z → Z → Prop} {R : X → X → Prop} {S : Y → Y → Prop}
    {f : Z → X ⊕ Y} (hf : Measurable f) (hF : ∀ x y, Q x y ↔ RelSum R S (f x) (f y))
    {A : Set Z} (ha : A ⊆ f ⁻¹' range Sum.inr)
    {g : W → Z} (hg : Measurable g) (hga : range g ⊆ A) (hG : ∀ x y, P x y ↔ Q (g x) (g y)) :
    BorelRed P S := by
  refine ⟨pickRight y₀ ∘ f ∘ g,(pickRight_measurable y₀).comp (hf.comp hg),?_⟩
  intro x y
  have h : P x y ↔ RelSum R S (f (g x)) (f (g y)) := (hG x y).trans (hF _ _)
  obtain ⟨u,hu⟩ := ha (hga (mem_range_self x))
  obtain ⟨v,hv⟩ := ha (hga (mem_range_self y))
  change Sum.inr u = f (g x) at hu
  change Sum.inr v = f (g y) at hv
  simpa only [← hu,← hv,Function.comp_def,RelSum,pickRight] using h

theorem exists_nonmeagre_section {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] {A : Set (X × Y)}
    (hA : BaireMeasurableSet A) (hN : ¬ IsMeagre A) : ∃ x, ¬ IsMeagre ((x, ·) ⁻¹' A) := by
  have h := (frequently_curry_iff (fun p => p ∈ A)).mp (hA.frequently_curry_of_not_isMeagre hN)
  exact h.exists

theorem eThree_in_prod_restriction {A : Set (Matrix × Matrix)} (hA : MeasurableSet A)
    (hAn : ¬ IsMeagre A) :
    ∃ g : Matrix → Matrix × Matrix, Measurable g ∧ range g ⊆ A ∧
      ∀ x y, CubeTrace.E3 x y ↔ EOneThree (g x) (g y) := by
  obtain ⟨u,hu⟩ := exists_nonmeagre_section hA.baireMeasurableSet hAn
  obtain ⟨f,hf,hSub,hR⟩ := eThree_restrict_nonmeagre _ (hA.preimage
    (measurable_const.prodMk measurable_id)) hu
  refine ⟨fun x => (u,f x),measurable_const.prodMk hf.measurable,
    by rintro _ ⟨x,rfl⟩; exact hSub (mem_range_self x),?_⟩
  intro x y
  exact (hR x y).trans ((and_iff_right (MarkedRoster.eventuallyEqual_equivalence.refl u)).symm)

theorem eOne_in_prod_restriction {A : Set (Matrix × Matrix)} (hA : MeasurableSet A)
    (hAn : ¬ IsMeagre A) :
    ∃ g : Matrix → Matrix × Matrix, Measurable g ∧ range g ⊆ A ∧
      ∀ x y, EOne x y ↔ EOneThree (g x) (g y) := by
  let e := Homeomorph.prodComm Matrix Matrix
  have hn : ¬ IsMeagre (e ⁻¹' A) := fun h => hAn ((isMeagre_preimage_homeo_iff e A).mp h)
  obtain ⟨u,hu⟩ := exists_nonmeagre_section
    (hA.preimage e.continuous.measurable).baireMeasurableSet hn
  obtain ⟨f,hf,hSub,hR⟩ := eOne_restrict_nonmeagre _ (hA.preimage
    (measurable_id.prodMk measurable_const)) hu
  refine ⟨fun x => (f x,u),hf.measurable.prodMk measurable_const,
    by rintro _ ⟨x,rfl⟩; exact hSub (mem_range_self x),?_⟩
  intro x y
  exact (hR x y).trans ((and_iff_left (MarkedRoster.eThree_equivalence.refl u)).symm)

theorem D_not_L : ¬ BorelRed Drel Lrel := by
  rintro ⟨f,hf,hF⟩
  let g : Base → Matrix ⊕ Matrix := f ∘ Sum.inr ∘ headMarked
  have hg : Measurable g := hf.comp (measurable_inr.comp MarkedRoster.measurable_headMarked)
  have hG (x y : Base) : HeadT x y ↔ Lrel (g x) (g y) := hF (Sum.inr (headMarked x)) (Sum.inr (headMarked y))
  let : BaireSpace Base := MarkedRoster.baire_base
  let : Nonempty Base := ⟨defaultBase⟩
  obtain ⟨A,hAB,hAn,hA⟩ := some_tag_nonmeagre hg
  obtain ⟨u,hu,hUA,hU⟩ := headMarked_retains_nonmeagre A hAB hAn
  rcases hA with hl | hr
  · exact eThree_not_eOne (eThree_to_headMarked.trans (reduction_on_left_tag
      (fun _ _ => false) hg hG hl hu hUA hU))
  · exact marked_not_eThree ((t_has_meager_spectrum_presentation.2.1).trans
      (reduction_on_right_tag (fun _ _ => false) hg hG hr hu hUA hU))

theorem eOneThree_not_D : ¬ BorelRed EOneThree Drel := by
  rintro ⟨f,hf,hF⟩
  let : Nonempty (Matrix × Matrix) := ⟨(fun _ _ => false, fun _ _ => false)⟩
  obtain ⟨A,hAB,hAn,hA⟩ := some_tag_nonmeagre hf
  rcases hA with hl | hr
  · obtain ⟨u,hu,hUA,hU⟩ := eThree_in_prod_restriction hAB hAn
    exact eThree_not_eOne (reduction_on_left_tag (fun _ _ => false) hf hF hl hu hUA hU)
  · obtain ⟨u,hu,hUA,hU⟩ := eOne_in_prod_restriction hAB hAn
    exact eOne_not_marked (reduction_on_right_tag (headMarked defaultBase) hf hF hr hu hUA hU)

theorem eThree_to_marked : BorelRed CubeTrace.E3 T.r :=
  eThree_to_headMarked.trans t_has_meager_spectrum_presentation.2.2.1

theorem L_to_D : BorelRed Lrel Drel := by
  obtain ⟨e,he,hE⟩ := eThree_to_marked
  refine ⟨Sum.map id e,(measurable_inl.comp measurable_id).sumElim (measurable_inr.comp he),?_⟩
  rintro (x | x) (y | y)
  · rfl
  · rfl
  · rfl
  · exact hE _ _

def tbit (b : Bool) : Cantor := fun _ => b

theorem tbit_false_true : ¬ CubeTrace.E0 (tbit false) (tbit true) := by
  intro h
  obtain ⟨n,hn⟩ := (CubeTrace.e0_iff_eventual _ _).mp h
  exact Bool.false_ne_true (hn n le_rfl)

theorem D_to_eOneThree : BorelRed Drel EOneThree := by
  obtain ⟨f,hf,hF⟩ := marked_to_eOneThree
  let c : Matrix := fun _ _ => false
  let u (x : Matrix) : Matrix × Matrix := (x,MarkedRoster.prependEThree (c,tbit false))
  let v (p : Marked) : Matrix × Matrix :=
    ((f p).1,MarkedRoster.prependEThree ((f p).2,tbit true))
  have hu : Measurable u := measurable_id.prodMk measurable_const
  have hv : Measurable v := (measurable_fst.comp hf).prodMk
    (MarkedRoster.measurable_prependEThree.comp ((measurable_snd.comp hf).prodMk measurable_const))
  refine ⟨Sum.elim u v,hu.sumElim hv,?_⟩
  rintro (x | x) (y | y)
  · exact (and_iff_left (MarkedRoster.eThree_equivalence.refl _)).symm
  · constructor
    · exact False.elim
    · intro h
      exact tbit_false_true (h.2 0)
  · constructor
    · exact False.elim
    · intro h
      exact tbit_false_true ((MarkedRoster.eThree_equivalence.symm h.2) 0)
  · refine (hF x y).trans ?_
    change (EOne (f x).1 (f y).1 ∧ CubeTrace.E3 (f x).2 (f y).2) ↔
      EOne (f x).1 (f y).1 ∧ CubeTrace.E3 (MarkedRoster.prependEThree ((f x).2,tbit true))
        (MarkedRoster.prependEThree ((f y).2,tbit true))
    exact and_congr_right fun _ => (and_iff_left
      (MarkedRoster.eThree_equivalence.refl (fun _ => tbit true) 0)).symm.trans
        (MarkedRoster.prependEThree_exact ((f x).2,tbit true) ((f y).2,tbit true))

theorem eOneThree_to_D_square : BorelRed EOneThree (RelProd Drel Drel) := by
  obtain ⟨e,he,hE⟩ := eThree_to_marked
  exact ⟨fun p => (Sum.inl p.1,Sum.inr (e p.2)),
    (measurable_inl.comp measurable_fst).prodMk (measurable_inr.comp (he.comp measurable_snd)),
    fun x y => and_congr_right fun _ => hE _ _⟩

def interleave (x y : Matrix) (j : ℕ) : Cantor := if j % 2 = 0 then x (j/2) else y (j/2)

theorem interleave_measurable : Measurable (fun p : Matrix × Matrix => interleave p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j % 2 = 0
  · simpa only [interleave,ite_eq_left h,Function.comp_def] using
      ((measurable_pi_apply (j/2)).comp measurable_fst :
        Measurable (fun p : Matrix × Matrix => p.1 (j/2)))
  · simpa only [interleave,ite_eq_right h,Function.comp_def] using
      ((measurable_pi_apply (j/2)).comp measurable_snd :
        Measurable (fun p : Matrix × Matrix => p.2 (j/2)))

theorem interleave_read (x y : Matrix) (j : ℕ) :
    interleave x y (2*j) = x j ∧ interleave x y (2*j+1) = y j := by
  have h : (2*j)/2 = j := by omega
  have h' : (2*j+1)/2 = j := by omega
  simp only [interleave,h,h',ite_eq_left (show (2*j)%2=0 by omega),
    ite_eq_right (show ¬(2*j+1)%2=0 by omega),and_self]

theorem interleave_eOne (x x' y y' : Matrix) :
    EOne x x' ∧ EOne y y' ↔ EOne (interleave x y) (interleave x' y') := by
  constructor
  · rintro ⟨⟨n,hn⟩,⟨m,hm⟩⟩
    refine ⟨2*max n m,fun j hj => ?_⟩
    by_cases h : j % 2 = 0
    · exact (ite_eq_left h).trans ((hn (j/2) (by omega)).trans (ite_eq_left h).symm)
    · exact (ite_eq_right h).trans ((hm (j/2) (by omega)).trans (ite_eq_right h).symm)
  · rintro ⟨n,hn⟩
    refine ⟨⟨n,fun j hj => ?_⟩,⟨n,fun j hj => ?_⟩⟩
    · simpa only [(interleave_read x y j).1,(interleave_read x' y' j).1] using hn (2*j) (by omega)
    · simpa only [(interleave_read x y j).2,(interleave_read x' y' j).2] using hn (2*j+1) (by omega)

theorem interleave_eThree (x x' y y' : Matrix) :
    CubeTrace.E3 x x' ∧ CubeTrace.E3 y y' ↔ CubeTrace.E3 (interleave x y) (interleave x' y') := by
  constructor
  · rintro ⟨hx,hy⟩ j
    by_cases h : j % 2 = 0
    · simpa only [interleave,ite_eq_left h] using hx (j/2)
    · simpa only [interleave,ite_eq_right h] using hy (j/2)
  · intro h
    constructor
    · intro j
      simpa only [(interleave_read x y j).1,(interleave_read x' y' j).1] using h (2*j)
    · intro j
      simpa only [(interleave_read x y j).2,(interleave_read x' y' j).2] using h (2*j+1)

theorem D_square_to_eOneThree : BorelRed (RelProd Drel Drel) EOneThree := by
  obtain ⟨f,hf,hF⟩ := D_to_eOneThree
  let out (p : (Matrix ⊕ Marked) × (Matrix ⊕ Marked)) :=
    (interleave (f p.1).1 (f p.2).1,interleave (f p.1).2 (f p.2).2)
  have h (i : Bool) : Measurable (fun p : (Matrix ⊕ Marked) × (Matrix ⊕ Marked) =>
      (if i then (f p.1).2 else (f p.1).1,if i then (f p.2).2 else (f p.2).1)) := by
    cases i
    · exact ((measurable_fst.comp hf).comp measurable_fst).prodMk
        ((measurable_fst.comp hf).comp measurable_snd)
    · exact ((measurable_snd.comp hf).comp measurable_fst).prodMk
        ((measurable_snd.comp hf).comp measurable_snd)
  refine ⟨out,(interleave_measurable.comp (h false)).prodMk (interleave_measurable.comp (h true)),?_⟩
  intro p q
  exact (and_congr (hF p.1 q.1) (hF p.2 q.2)).trans
    ⟨fun ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ => ⟨(interleave_eOne _ _ _ _).mp ⟨h1,h3⟩,
      (interleave_eThree _ _ _ _).mp ⟨h2,h4⟩⟩,
      fun ⟨h1,h2⟩ => ⟨⟨((interleave_eOne _ _ _ _).mpr h1).1,((interleave_eThree _ _ _ _).mpr h2).1⟩,
        ⟨((interleave_eOne _ _ _ _).mpr h1).2,((interleave_eThree _ _ _ _).mpr h2).2⟩⟩⟩

theorem Drel_equivalence : Equivalence Drel := by
  constructor
  · rintro (x | x)
    · exact MarkedRoster.eventuallyEqual_equivalence.refl x
    · exact T.iseqv.refl x
  · rintro (x | x) (y | y) h
    · exact MarkedRoster.eventuallyEqual_equivalence.symm h
    · exact False.elim h
    · exact False.elim h
    · exact T.iseqv.symm h
  · rintro (x | x) (y | y) (z | z) h g
    · exact MarkedRoster.eventuallyEqual_equivalence.trans h g
    · exact False.elim g
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim g
    · exact T.iseqv.trans h g

theorem Drel_borel : MeasurableSet {p : (Matrix ⊕ Marked) × (Matrix ⊕ Marked) | Drel p.1 p.2} := by
  let U : Set (Matrix ⊕ Marked) := range Sum.inl
  let V : Set (Matrix ⊕ Marked) := range Sum.inr
  let a : Matrix := fun _ _ => false
  let b : Marked := headMarked defaultBase
  let l (p : (Matrix ⊕ Marked) × (Matrix ⊕ Marked)) :=
      (pickLeft (Y := Marked) a p.1,pickLeft a p.2)
  let r (p : (Matrix ⊕ Marked) × (Matrix ⊕ Marked)) :=
      (pickRight (X := Matrix) b p.1,pickRight b p.2)
  have hEq : {p : (Matrix ⊕ Marked) × (Matrix ⊕ Marked) | Drel p.1 p.2} =
      ((U ×ˢ U) ∩ l ⁻¹' {p | EOne p.1 p.2}) ∪
        ((V ×ˢ V) ∩ r ⁻¹' {p | T p.1 p.2}) := by
    ext ⟨x,y⟩
    cases x <;> cases y <;> simp [Drel,RelSum,U,V,l,r,pickLeft,pickRight]
  rw [hEq]
  have hU : MeasurableSet U := measurableSet_range_inl
  have hV : MeasurableSet V := measurableSet_range_inr
  have hl : Measurable l := ((pickLeft_measurable a).comp measurable_fst).prodMk
    ((pickLeft_measurable a).comp measurable_snd)
  have hr : Measurable r := ((pickRight_measurable b).comp measurable_fst).prodMk
    ((pickRight_measurable b).comp measurable_snd)
  exact ((hU.prod hU).inter (MarkedRoster.measurableSet_eventuallyEqual.preimage hl)).union
    ((hV.prod hV).inter (MarkedRoster.measurableSet_T.preimage hr))

/-- Corollary 9.4.8 (mr:kl-interval), with all strictness and square directions. -/
theorem kechris_louveau_strict_interval :
    Equivalence Drel ∧
    MeasurableSet {p : (Matrix ⊕ Marked) × (Matrix ⊕ Marked) | Drel p.1 p.2} ∧
    BorelRed Lrel Drel ∧ ¬ BorelRed Drel Lrel ∧ BorelRed Drel EOneThree ∧
      ¬ BorelRed EOneThree Drel ∧
      BorelRed (RelProd Drel Drel) EOneThree ∧ BorelRed EOneThree (RelProd Drel Drel) :=
  ⟨Drel_equivalence,Drel_borel,L_to_D,D_not_L,D_to_eOneThree,eOneThree_not_D,
    D_square_to_eOneThree,eOneThree_to_D_square⟩

#print axioms kechris_louveau_strict_interval
end InvariantsUniversality.MarkedFreeze

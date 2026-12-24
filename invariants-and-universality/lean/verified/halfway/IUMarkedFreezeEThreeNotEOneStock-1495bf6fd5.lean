import IUMarkedFreezeTheorem945Stock

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory
open JPCube (Cantor)
open scoped Topology

abbrev Baire := ℕ → ℕ

def headTail (A : Type*) [TopologicalSpace A] (k : ℕ) :
    (ℕ → A) ≃ₜ (Fin k → A) × (ℕ → A) where
  toEquiv := {
    toFun := fun x => (fun i => x i.val,fun j => x (j+k))
    invFun := fun p i => if h : i < k then p.1 ⟨i,h⟩ else p.2 (i-k)
    left_inv := by
      intro x
      funext j
      by_cases h : j < k
      · simp only [dite_eq_left h]
      · simp only [dite_eq_right h, Nat.sub_add_cancel (Nat.le_of_not_gt h)]
    right_inv := by
      intro p
      apply Prod.ext
      · funext j
        simp only [dite_eq_left j.isLt]
      · funext j
        simp only [dite_eq_right (show ¬j+k < k by omega),Nat.add_sub_cancel] }
  continuous_toFun := (continuous_pi fun i => continuous_apply i.val).prodMk
    (continuous_pi fun i => continuous_apply (i+k))
  continuous_invFun := by
    apply continuous_pi
    intro j
    by_cases h : j < k
    · simpa only [dite_eq_left h,Function.comp_def] using
        (continuous_apply (⟨j,h⟩ : Fin k)).comp
          (continuous_fst : Continuous (Prod.fst : (Fin k → A) × (ℕ → A) → (Fin k → A)))
    · simpa only [dite_eq_right h,Function.comp_def] using
        (continuous_apply (j-k)).comp
          (continuous_snd : Continuous (Prod.snd : (Fin k → A) × (ℕ → A) → (ℕ → A)))

noncomputable def flipCode (n : ℕ) : Finset ℕ := (Encodable.decode (α := Finset ℕ) n).getD ∅

theorem flipCode_encode (s : Finset ℕ) : flipCode (Encodable.encode s) = s := by
  simp [flipCode]

noncomputable def action (p : Matrix × Baire) : Matrix :=
  fun j => JPCube.flip (flipCode (p.2 j)) (p.1 j)

theorem continuous_standardFlip : Continuous (fun p : Cantor × ℕ =>
    JPCube.flip (flipCode p.2) p.1) := by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_prod_iff.mpr
  intro x n h
  refine ⟨(JPCube.flip (flipCode n)) ⁻¹' U,{n},hU.preimage (JPCube.continuous_flip _),
    isOpen_discrete _,h,mem_singleton _,?_⟩
  rintro ⟨y,m⟩ ⟨hy,hm⟩
  have he : m = n := hm
  subst m
  exact hy

theorem continuous_action : Continuous action := by
  apply continuous_pi
  intro j
  have h : Continuous (fun p : Matrix × Baire => (p.1 j,p.2 j)) :=
    ((continuous_apply j).comp continuous_fst).prodMk
      ((continuous_apply j).comp continuous_snd)
  exact continuous_standardFlip.comp h

noncomputable def actionHomeo : Matrix × Baire ≃ₜ Matrix × Baire where
  toEquiv := {
    toFun := fun p => (action p,p.2)
    invFun := fun p => (action p,p.2)
    left_inv := fun p => Prod.ext (funext fun j => JPCube.flip_flip _ (p.1 j)) rfl
    right_inv := fun p => Prod.ext (funext fun j => JPCube.flip_flip _ (p.1 j)) rfl }
  continuous_toFun := continuous_action.prodMk continuous_snd
  continuous_invFun := continuous_action.prodMk continuous_snd

theorem isOpenMap_action : IsOpenMap action := isOpenMap_fst.comp actionHomeo.isOpenMap

theorem action_eThree (x : Matrix) (p : Baire) : CubeTrace.E3 x (action (x,p)) :=
  fun j => AnchorLookup.e0_flip (flipCode (p j)) (x j)

noncomputable def rawChart (k : ℕ) (p : Fin k → ℕ) (x t : Matrix) : Matrix :=
  (headTail Cantor k).symm (fun i => JPCube.flip (flipCode (p i)) (x i.val),t)

theorem rawChart_tail (k : ℕ) (p : Fin k → ℕ) (x t : Matrix) (j : ℕ) :
    rawChart k p x t (j+k) = t j := by
  change (if h : j+k < k then _ else t (j+k-k)) = t j
  simp only [dite_eq_right (show ¬j+k < k by omega),Nat.add_sub_cancel]

theorem rawChart_properties (k : ℕ) (p : Fin k → ℕ) :
    Continuous (fun q : Matrix × Matrix => rawChart k p q.1 q.2) ∧
    IsOpenMap (fun q : Matrix × Matrix => rawChart k p q.1 q.2) := by
  let e := Homeomorph.piCongrRight fun i : Fin k => JPCube.flipHomeomorph (flipCode (p i))
  let f := e ∘ Prod.fst ∘ headTail Cantor k
  have hfc : Continuous f := e.continuous.comp (continuous_fst.comp (headTail Cantor k).continuous)
  have hfo : IsOpenMap f := e.isOpenMap.comp (isOpenMap_fst.comp (headTail Cantor k).isOpenMap)
  exact ⟨(headTail Cantor k).symm.continuous.comp (hfc.prodMap continuous_id),
    (headTail Cantor k).symm.isOpenMap.comp
      (hfo.prodMap (Homeomorph.refl Matrix).isOpenMap)⟩

def actionChart (k : ℕ) (p : Fin k → ℕ) (t : Baire) : Baire := (headTail ℕ k).symm (p,t)

theorem actionChart_properties (k : ℕ) (p : Fin k → ℕ) :
    Continuous (actionChart k p) ∧ IsOpenMap (actionChart k p) := by
  refine ⟨(headTail ℕ k).symm.continuous.comp (continuous_const.prodMk continuous_id),
    (headTail ℕ k).symm.isOpenMap.comp ?_⟩
  intro W hW
  rw [show (fun t : Baire => (p,t)) '' W = {p} ×ˢ W by
    ext ⟨q,t⟩
    simp [eq_comm,and_comm]]
  exact (isOpen_discrete _).prod hW

theorem actionChart_in (p : Baire) (k : ℕ) (t : Baire) :
    actionChart k (fun i : Fin k => p i.val) t ∈ PiNat.cylinder p k := by
  apply PiNat.mem_cylinder_iff.mpr
  intro i hi
  change (if h : i < k then _ else _) = _
  simp only [dite_eq_left hi]

noncomputable def tailAction (k : ℕ) (x : Matrix) (g : Baire) : Matrix :=
  fun j => JPCube.flip (flipCode (g j)) (x (j+k))

theorem action_rawChart (k : ℕ) (p : Fin k → ℕ) (x : Matrix) (g : Baire) :
    action (x,actionChart k p g) = rawChart k p x (tailAction k x g) := by
  funext j
  by_cases hj : j < k
  · change JPCube.flip (flipCode (if h : j < k then p ⟨j,h⟩ else g (j-k))) (x j) =
      if h : j < k then JPCube.flip (flipCode (p ⟨j,h⟩)) (x j) else _
    simp only [dite_eq_left hj]
  · change JPCube.flip (flipCode (if h : j < k then p ⟨j,h⟩ else g (j-k))) (x j) =
      if h : j < k then _ else tailAction k x g (j-k)
    simp only [dite_eq_right hj,tailAction,Nat.sub_add_cancel (Nat.le_of_not_gt hj)]

theorem continuous_tailAction (k : ℕ) (x : Matrix) : Continuous (tailAction k x) :=
  continuous_pi fun j => continuous_standardFlip.comp (continuous_const.prodMk (continuous_apply j))

theorem denseRange_tailAction (k : ℕ) (x : Matrix) : DenseRange (tailAction k x) := by
  change Dense (range (tailAction k x))
  rw [dense_iff_inter_open]
  intro O hO hne
  obtain ⟨F,hF⟩ := exists_bankFlip_into hO hne (fun j => x (j+k))
  let g : Baire := fun j => Encodable.encode (bankFlips F j)
  refine ⟨tailAction k x g,?_ ,mem_range_self g⟩
  have h : tailAction k x g = bankFlip F (fun j => x (j+k)) := by
    funext j
    change JPCube.flip (flipCode (Encodable.encode (bankFlips F j))) _ = JPCube.flip (bankFlips F j) _
    rw [flipCode_encode]
  exact h ▸ hF

#print axioms isOpenMap_action
#print axioms actionChart_properties
#print axioms rawChart_properties
#print axioms denseRange_tailAction
end InvariantsUniversality.MarkedFreeze

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory
open JPCube (Cantor)
open scoped Topology

def EOne (x y : Matrix) : Prop := MarkedRoster.eventuallyEqual x y

theorem readable_category (f : Matrix → Matrix) (hf : Measurable f) :
    ∃ (U : ℕ → ℕ → Bool → Set Matrix) (C : Set Matrix),
      (∀ j d b, IsOpen (U j d b)) ∧ C ∈ residual Matrix ∧
      ∀ x ∈ C, ∀ j d b, f x j d = b ↔ x ∈ U j d b := by
  have h (j d : ℕ) (b : Bool) :
      ∃ O : Set Matrix, IsOpen O ∧ {x | f x j d = b} =ᵇ O := by
    have hm : Measurable (fun x => f x j d) :=
      (measurable_pi_apply d).comp ((measurable_pi_apply j).comp hf)
    exact (hm (measurableSet_singleton b)).residualEq_isOpen
  choose U hU hEq using h
  let C := {x : Matrix | ∀ j d b, f x j d = b ↔ x ∈ U j d b}
  have hC : C ∈ residual Matrix := eventually_countable_forall.mpr fun j =>
    eventually_countable_forall.mpr fun d => eventually_countable_forall.mpr fun b =>
      eventuallyEqSet_iff.mp (hEq j d b)
  exact ⟨U,C,hU,hC,fun _ hx => hx⟩

theorem residual_preimage_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hc : Continuous f) (ho : IsOpenMap f) {C : Set Y} (hC : C ∈ residual Y) :
    f ⁻¹' C ∈ residual X := by
  have hM : IsMeagre Cᶜ := by simpa only [IsMeagre,compl_compl] using hC
  simpa only [IsMeagre,preimage_compl,compl_compl] using hM.preimage_of_isOpenMap hc ho

/-- The exact ordinary ZFC obstruction used by the countable-power paragraph:
E₃ does not Borel reduce to eventual equality of whole Cantor rows (E₁). -/
theorem eThree_not_eOne :
    ¬ ∃ f : Matrix → Matrix, Measurable f ∧ ∀ x y, CubeTrace.E3 x y ↔ EOne (f x) (f y) := by
  classical
  rintro ⟨f,hf,hRed⟩
  obtain ⟨U,C,hU,hC,hRead⟩ := readable_category f hf
  let W (n : ℕ) : Set (Matrix × Baire) := {p | ∀ j ≥ n, f p.1 j = f (action p) j}
  have hWB (n : ℕ) : MeasurableSet (W n) := by
    have hEq : W n = ⋂ j ∈ {j : ℕ | n ≤ j}, {p : Matrix × Baire | f p.1 j = f (action p) j} := by
      ext p
      simp [W]
    rw [hEq]
    exact MeasurableSet.biInter (Set.to_countable _) fun j _ =>
      measurableSet_eq_fun ((measurable_pi_apply j).comp (hf.comp measurable_fst))
        ((measurable_pi_apply j).comp (hf.comp continuous_action.measurable))
  have hCover : (⋃ n, W n) = univ := by
    ext ⟨x,p⟩
    exact ⟨fun _ => mem_univ _,fun _ => mem_iUnion.mpr ((hRed _ _).mp (action_eThree x p))⟩
  let : Nonempty (Matrix × Baire) := ⟨(fun _ _ => false,fun _ => 0)⟩
  have hpos : ∃ n, ¬ IsMeagre (W n) := by
    by_contra! hm
    exact not_isMeagre_of_mem_residual (univ_mem : (univ : Set (Matrix × Baire)) ∈ residual _)
      (hCover ▸ isMeagre_iUnion hm)
  obtain ⟨n,hn⟩ := hpos
  obtain ⟨O,hO,heq⟩ := (hWB n).residualEq_isOpen
  have hO' : O.Nonempty := by
    by_contra hn'
    apply hn
    change ∀ᶠ q in residual _, q ∉ W n
    filter_upwards [eventuallyEqSet_iff.mp heq] with q hq
    exact fun h => hn' ⟨q,hq.mp h⟩
  obtain ⟨⟨x0,p0⟩,h0⟩ := hO'
  obtain ⟨V,P,hV,hP,hx0,hp0,hVP⟩ := isOpen_prod_iff.mp hO x0 p0 h0
  obtain ⟨Q,⟨p1,k,rfl⟩,hp1,hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open hp0 hP
  let fixedHead : Fin k → ℕ := fun i => p1 i.val
  have hEqres : ∀ᶠ x in residual Matrix, x ∈ V →
      ∀ᶠ p in residual Baire, p ∈ P → (x,p) ∈ W n := by
    filter_upwards [TauCeti.eventually_eventually_left_of_mem_residual (eventuallyEqSet_iff.mp heq)]
      with x hx h
    exact hx.mono fun p hp hpp => hp.mpr (hVP ⟨h,hpp⟩)
  have hCres : ∀ᶠ x in residual Matrix, ∀ᶠ p in residual Baire, action (x,p) ∈ C :=
    TauCeti.eventually_eventually_left_of_mem_residual (residual_preimage_open
      continuous_action isOpenMap_action hC)
  have hRres : ∀ᶠ x in residual Matrix, ∀ᶠ t in residual Matrix, rawChart k fixedHead x t ∈ C :=
    TauCeti.eventually_eventually_left_of_mem_residual (residual_preimage_open
      (rawChart_properties k fixedHead).1 (rawChart_properties k fixedHead).2 hC)
  obtain ⟨x,⟨⟨hxEq,hxC⟩,hxChart⟩,hxV⟩ :=
    (dense_of_mem_residual ((hEqres.and hCres).and hRres)).exists_mem_open hV ⟨x0,hx0⟩
  let G := {p : Baire | (p ∈ P → (x,p) ∈ W n) ∧ action (x,p) ∈ C}
  have hG : G ∈ residual Baire := (hxEq hxV).and hxC
  have hCG : ∀ᶠ t in residual Baire, actionChart k fixedHead t ∈ G :=
    residual_preimage_open (actionChart_properties k fixedHead).1 (actionChart_properties k fixedHead).2 hG
  let : Nonempty Matrix := ⟨fun _ _ => false⟩
  have hM : IsMeagre {t : Matrix | CubeTrace.E0 (x k) (t 0)} :=
    (AnchorLookup.e0_class_meagre (x k)).preimage_of_isOpenMap
      (continuous_apply 0 : Continuous (fun t : Matrix => t 0)) (isOpenMap_eval 0)
  obtain ⟨t,htC,htNe⟩ := (dense_of_mem_residual (hxChart.and hM)).nonempty
  let y := rawChart k fixedHead x t
  have hyE : ¬ CubeTrace.E3 x y := by
    intro h
    apply htNe
    change CubeTrace.E0 (x k) (t 0)
    have ht := rawChart_tail k fixedHead x t 0
    simp only [Nat.zero_add] at ht
    have hk := h k
    change CubeTrace.E0 (x k) (rawChart k fixedHead x t k) at hk
    rwa [ht] at hk
  apply hyE
  apply (hRed x y).mpr
  refine ⟨n,fun j hj => funext fun d => ?_⟩
  let b := f y j d
  have hyU : y ∈ U j d b := (hRead y htC j d b).mp rfl
  let V' := (rawChart k fixedHead x) ⁻¹' U j d b
  have hc : Continuous (rawChart k fixedHead x) :=
    (rawChart_properties k fixedHead).1.comp (continuous_const.prodMk continuous_id)
  have hV' : IsOpen V' := (hU j d b).preimage hc
  have he : ((tailAction k x) ⁻¹' V').Nonempty :=
    (denseRange_tailAction k x).exists_mem_open hV' ⟨t,hyU⟩
  obtain ⟨p,hpGood,hpTest⟩ := (dense_of_mem_residual hCG).exists_mem_open
    (hV'.preimage (continuous_tailAction k x)) he
  have hpP : actionChart k fixedHead p ∈ P := hsub (actionChart_in p1 k p)
  have hq := hpGood.1 hpP j hj
  have hb : f (action (x,actionChart k fixedHead p)) j d = b := by
    apply (hRead _ hpGood.2 j d b).mpr
    rwa [action_rawChart]
  exact (congrFun hq d).trans hb

#print axioms readable_category
#print axioms eThree_not_eOne
end InvariantsUniversality.MarkedFreeze

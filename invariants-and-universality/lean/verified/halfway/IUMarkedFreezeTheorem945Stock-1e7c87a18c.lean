import IUMarkedFreezeIndexReadStock

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory
open MarkedRoster (Base Marked T sameBase)
open scoped Topology

abbrev Bases := ℕ → Base
abbrev Indices := GridOf ℕ
abbrev MarkedRows := ℕ → Marked

def baseRowsHomeo : Bases ≃ₜ Base where
  toEquiv := {
    toFun := fun a j => a (Nat.unpair j).1 (Nat.unpair j).2
    invFun := fun b j i => b (Nat.pair j i)
    left_inv := by intro a; funext j i; simp
    right_inv := by intro b; funext j; simp }
  continuous_toFun := continuous_pi fun j => (continuous_apply (Nat.unpair j).2).comp
    (continuous_apply (Nat.unpair j).1)
  continuous_invFun := continuous_pi fun j => continuous_pi fun i => continuous_apply (Nat.pair j i)

theorem bases_baire : BaireSpace Bases := by
  let : BaireSpace Base := MarkedRoster.baire_base
  exact baseRowsHomeo.symm.baireSpace

noncomputable def defaultBase : Base := by
  refine fun _ => ⟨fun i k => decide (i = k), ?_⟩
  intro i j h
  have he := congrFun h i
  simpa [eq_comm] using he

def naturalMarked (a : Base) (x : ℕ → ℕ) : Marked :=
  ⟨(a,fun i => (a i).val (x i)),fun i => mem_range_self (x i)⟩

theorem measurable_naturalMarked : Measurable (fun p : Base × (ℕ → ℕ) =>
    naturalMarked p.1 p.2) := by
  apply Measurable.subtype_mk
  refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i => ?_)
  let e : MarkedRoster.Row × ℕ → (ℕ → Bool) := fun q => q.1.val q.2
  have he : Measurable e := measurable_from_prod_countable_left fun j =>
    (measurable_pi_apply j).comp measurable_subtype_coe
  have hpair : Measurable (fun p : Base × (ℕ → ℕ) => (p.1 i,p.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact he.comp hpair

def naturalRows (a : Bases) (x : Indices) : MarkedRows :=
  fun r => naturalMarked (a r) (x r)

theorem measurable_naturalRows : Measurable (fun p : Bases × Indices => naturalRows p.1 p.2) :=
  measurable_pi_iff.mpr fun r => by
    have hpair : Measurable (fun p : Bases × Indices => (p.1 r,p.2 r)) :=
      ((measurable_pi_apply r).comp measurable_fst).prodMk
        ((measurable_pi_apply r).comp measurable_snd)
    exact measurable_naturalMarked.comp hpair

theorem naturalMarked_eventual {a : Base} {x y : ℕ → ℕ}
    (hxy : MarkedRoster.eventuallyEqual x y) : T (naturalMarked a x) (naturalMarked a y) := by
  obtain ⟨n,hn⟩ := hxy
  exact ⟨MarkedRoster.sameBase_equivalence.refl _, ⟨n,fun j hj => congrArg (a j).val (hn j hj)⟩⟩

def readBinary (q : ChoiceBank) (b : Matrix) : Indices := fun r j => selected (q r j) (b r j)

theorem continuous_readBinary (q : ChoiceBank) : Continuous (readBinary q) :=
  continuous_pi fun r => continuous_pi fun j =>
    (continuous_of_discreteTopology (f := selected (q r j))).comp
      ((continuous_apply j).comp (continuous_apply r))

theorem binaryRows_hom (a : Bases) (q : ChoiceBank) {x y : Matrix} (h : CubeTrace.E3 x y) :
    ∀ r, T (naturalRows a (readBinary q x) r) (naturalRows a (readBinary q y) r) := by
  intro r
  obtain ⟨n,hn⟩ := (CubeTrace.e0_iff_eventual _ _).mp (h r)
  exact naturalMarked_eventual ⟨n,fun j hj => congrArg (selected (q r j)) (hn j hj)⟩

def PairAgreement {Y : Type*} (G : Y → Y → Prop) (g : MarkedRows → Y) (k : ℕ) :
    Set (Bases × PairInputs k ℕ) :=
  {p | G (g (naturalRows p.1 (fullChoice k false p.2)))
       (g (naturalRows p.1 (fullChoice k true p.2)))}

theorem pairAgreement_borel {Y : Type*} [MeasurableSpace Y] {G : Y → Y → Prop}
    (hGB : MeasurableSet {p : Y × Y | G p.1 p.2}) {g : MarkedRows → Y} (hg : Measurable g)
    (k : ℕ) : MeasurableSet (PairAgreement G g k) := by
  have hRead (b : Bool) : Measurable (fun p : Bases × PairInputs k ℕ =>
      g (naturalRows p.1 (fullChoice k b p.2))) :=
    hg.comp (measurable_naturalRows.comp (measurable_fst.prodMk
      ((continuous_fullChoice k b).measurable.comp measurable_snd)))
  exact hGB.preimage ((hRead false).prodMk (hRead true))

theorem exists_nonmeagre_pairAgreement {Y : Type*} [MeasurableSpace Y]
    (G : Y → Y → Prop) (hG : Equivalence G)
    (hGB : MeasurableSet {p : Y × Y | G p.1 p.2}) (g : MarkedRows → Y) (hg : Measurable g)
    (hHom : ∀ p q : MarkedRows, (∀ r, T (p r) (q r)) → G (g p) (g q))
    (hNeg : ¬ ∃ f : Matrix → Y, Measurable f ∧ ∀ x y, CubeTrace.E3 x y ↔ G (f x) (f y)) :
    ∃ k, ¬ IsMeagre (PairAgreement G g k) := by
  classical
  by_contra! hAll
  let : BaireSpace Bases := bases_baire
  let : Nonempty Bases := ⟨fun _ => defaultBase⟩
  let : Nonempty ChoiceBank := ⟨fun _ _ => ⟨(0,1), by decide⟩⟩
  have read (k : ℕ) :
      ∀ᶠ a : Bases in residual Bases,
        ∀ᶠ q : ChoiceBank in residual ChoiceBank,
          IsMeagre {p : PairInputs k Bool | (a,indexRead k (q,p)) ∈ PairAgreement G g k} := by
    let v := Prod.map (id : Bases → Bases) (indexRead k)
    have hm : IsMeagre (v ⁻¹' PairAgreement G g k) :=
      (hAll k).preimage_of_isOpenMap (continuous_id.prodMap (continuous_indexRead k))
        ((Homeomorph.refl Bases).isOpenMap.prodMap (isOpenMap_indexRead k))
    have h := hm.eventually_isMeagre_curry_left
    filter_upwards [h] with a ha
    exact ha.eventually_isMeagre_curry_left
  obtain ⟨a,ha⟩ := (dense_of_mem_residual (eventually_countable_forall.mpr read)).nonempty
  obtain ⟨q,hq⟩ := (dense_of_mem_residual (eventually_countable_forall.mpr ha)).nonempty
  let f : Matrix → Y := fun x => g (naturalRows a (readBinary q x))
  have hf : Measurable f := hg.comp (measurable_naturalRows.comp
    (measurable_const.prodMk (continuous_readBinary q).measurable))
  let R : Matrix → Matrix → Prop := fun x y => G (f x) (f y)
  have hR : Equivalence R := ⟨fun _ => hG.refl _,fun h => hG.symm h,fun h v => hG.trans h v⟩
  have hER : ∀ x y, CubeTrace.E3 x y → R x y :=
    fun _ _ h => hHom _ _ (binaryRows_hom a q h)
  let : PolishSpace Matrix := (PolishSpace.mk : PolishSpace (ℕ → ℕ → Bool))
  have hm : MeasurableSet {p : Matrix × Matrix | R p.1 p.2} :=
    hGB.preimage ((hf.comp measurable_fst).prodMk (hf.comp measurable_snd))
  rcases shani_analytic_dichotomy R hR hm.analyticSet hER with ⟨v,hv,hEq⟩ | ⟨k,C,hC,hEq⟩
  · exact hNeg ⟨f ∘ v,hf.comp hv.measurable,hEq⟩
  · have ho (b : Bool) : (fullChoice k b : PairInputs k Bool → Matrix) ⁻¹' C ∈
        residual (PairInputs k Bool) := by
      have hm' : IsMeagre Cᶜ := by simpa only [IsMeagre, compl_compl] using hC
      simpa only [IsMeagre, preimage_compl, compl_compl] using
        hm'.preimage_of_isOpenMap (continuous_fullChoice k b) (isOpenMap_fullChoice k b)
    let S := {p : PairInputs k Bool | (a,indexRead k (q,p)) ∈ PairAgreement G g k}
    have hRes : S ∈ residual (PairInputs k Bool) := by
      filter_upwards [ho false, ho true] with p hP hQ
      have hr := hEq _ hP _ hQ (fun j hj =>
        (CubeTrace.e0_iff_eventual _ _).mpr ⟨0,fun d _ =>
          congrFun (fullChoice_eq_off k j (Nat.ne_of_lt hj) p) d⟩)
      change G (g (naturalRows a (fullChoice k false (indexRead k (q,p)))))
        (g (naturalRows a (fullChoice k true (indexRead k (q,p)))))
      rw [indexRead_full, indexRead_full]
      exact hr
    exact not_isMeagre_of_mem_residual hRes (hq k)

#print axioms exists_nonmeagre_pairAgreement
end InvariantsUniversality.MarkedFreeze

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory
open MarkedRoster (Base Marked T)
open scoped Topology

abbrev MoveCode (A : Type*) := Σ F : Finset ℕ, F → A × A

noncomputable def pointSwap {A : Type*} (c : MoveCode A) (i : ℕ) : Equiv.Perm A := by
  classical
  exact if h : i ∈ c.1 then Equiv.swap (c.2 ⟨i,h⟩).1 (c.2 ⟨i,h⟩).2 else Equiv.refl A

noncomputable def pointSwaps {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (c : MoveCode A) : (ℕ → A) ≃ₜ (ℕ → A) where
  toEquiv := Equiv.piCongrRight (pointSwap c)
  continuous_toFun := continuous_pi fun i =>
    (continuous_of_discreteTopology (f := pointSwap c i)).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i =>
    (continuous_of_discreteTopology (f := (pointSwap c i).symm)).comp (continuous_apply i)

theorem pointSwaps_eventual {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (c : MoveCode A) (x : ℕ → A) : MarkedRoster.eventuallyEqual x (pointSwaps c x) := by
  obtain ⟨N,hN⟩ := c.1.bddAbove
  refine ⟨N+1, fun i hi => ?_⟩
  have hi' : i ∉ c.1 := fun h => by have := hN h; omega
  change x i = pointSwap c i (x i)
  simp only [pointSwap, dite_eq_right hi', Equiv.refl_apply]

theorem exists_pointSwaps_into {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {O : Set (ℕ → A)} (hO : IsOpen O) (hne : O.Nonempty) (x : ℕ → A) :
    ∃ c, pointSwaps c x ∈ O := by
  classical
  obtain ⟨y,hy⟩ := hne
  obtain ⟨F,U,hU,hSub⟩ := isOpen_pi_iff.mp hO y hy
  let c : MoveCode A := ⟨F,fun i => (x i,y i)⟩
  refine ⟨c,hSub ?_⟩
  intro i hi
  have he : pointSwaps c x i = y i := by
    change i ∈ F at hi
    change pointSwap c i (x i) = y i
    simp only [pointSwap,c,dite_eq_left hi,Equiv.swap_apply_left]
  exact he ▸ (hU i hi).2

theorem index_zero_one {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Countable A]
    {D : Set (ℕ → A)} (hD : BaireMeasurableSet D)
    (hi : ∀ x y : ℕ → A, MarkedRoster.eventuallyEqual x y → (x ∈ D ↔ y ∈ D)) :
    IsMeagre D ∨ D ∈ residual (ℕ → A) := by
  classical
  by_cases hm : IsMeagre D
  · exact Or.inl hm
  right
  obtain ⟨O,hO,hDO⟩ := hD.residualEq_isOpen
  have hDO' := eventuallyEqSet_iff.mp hDO
  have hne : O.Nonempty := by
    by_contra hn
    apply hm
    change ∀ᶠ y in residual _, y ∉ D
    filter_upwards [hDO'] with y hy
    exact fun hd => hn ⟨y,hy.mp hd⟩
  have hbad : IsMeagre (O \ D) := by
    change ∀ᶠ y in residual _, y ∉ O \ D
    filter_upwards [hDO'] with y hy
    exact fun hb => hb.2 (hy.mpr hb.1)
  have hall (c : MoveCode A) : ∀ᶠ x in residual (ℕ → A), pointSwaps c x ∉ O \ D :=
    hbad.preimage_of_isOpenMap (pointSwaps c).continuous (pointSwaps c).isOpenMap
  filter_upwards [eventually_countable_forall.mpr hall] with x hx
  obtain ⟨c,hc⟩ := exists_pointSwaps_into hO hne x
  apply (hi x (pointSwaps c x) (pointSwaps_eventual c x)).mpr
  by_contra hc'
  exact hx c ⟨hc,hc'⟩

theorem isMeagre_preimage_homeo_iff {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (e : X ≃ₜ Z) (V : Set Z) : IsMeagre (e ⁻¹' V) ↔ IsMeagre V := by
  constructor
  · intro h
    have hh := h.preimage_of_isOpenMap e.symm.continuous e.symm.isOpenMap
    rw [show e.symm ⁻¹' (e ⁻¹' V) = V by ext z; simp] at hh
    exact hh
  · exact fun h => h.preimage_of_isOpenMap e.continuous e.isOpenMap

theorem exists_open_residual_sections {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] [BaireSpace Y] {S : Set (X × Y)}
    (hBP : BaireMeasurableSet S) (hPos : ¬ IsMeagre S)
    (hZeroOne : ∀ x : X, IsMeagre ((x, ·) ⁻¹' S) ∨ ((x, ·) ⁻¹' S) ∈ residual Y) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      ∀ᶠ x in residual X, x ∈ U → ∀ᶠ y in residual Y, (x,y) ∈ S := by
  obtain ⟨O,hO,hSO⟩ := hBP.residualEq_isOpen
  have hEq := eventuallyEqSet_iff.mp hSO
  have hne : O.Nonempty := by
    by_contra hn
    apply hPos
    change ∀ᶠ y in residual _, y ∉ S
    filter_upwards [hEq] with y hy
    exact fun hd => hn ⟨y,hy.mp hd⟩
  obtain ⟨⟨x,y⟩,hxy⟩ := hne
  obtain ⟨U,V,hU,hV,hx,hy,hRect⟩ := isOpen_prod_iff.mp hO x y hxy
  refine ⟨U,hU,⟨x,hx⟩,?_⟩
  filter_upwards [TauCeti.eventually_eventually_left_of_mem_residual hEq] with a ha hA
  apply (hZeroOne a).resolve_left
  intro hm
  have hEv : ∀ᶠ b in residual Y, b ∉ V := by
    filter_upwards [ha, hm] with b hb hB hC
    exact hB (hb.mpr (hRect ⟨hA,hC⟩))
  obtain ⟨b,hb,hbV⟩ := (dense_of_mem_residual hEv).exists_mem_open hV ⟨y,hy⟩
  exact hb hbV

abbrev OffRows (k : ℕ) := {i : ℕ // i ≠ k}
abbrev Outside (k : ℕ) := (OffRows k → Base) × (OffCells k → ℕ)

def baseAt (k : ℕ) (o : Outside k) (a : Base) : Bases :=
  fun j => if hj : j = k then a else o.1 ⟨j,hj⟩

def pairPlacement (k : ℕ) :
    (Outside k × (Base × ((ℕ → ℕ) × (ℕ → ℕ)))) ≃ₜ (Bases × PairInputs k ℕ) where
  toEquiv := {
    toFun := fun p => (baseAt k p.1 p.2.1,p.1.2,p.2.2)
    invFun := fun p => ((fun j => p.1 j.val,p.2.1), p.1 k,p.2.2)
    left_inv := by
      rintro ⟨⟨o,s⟩,⟨a,v⟩⟩
      simp only [Prod.mk.injEq, and_true]
      refine ⟨?_, by simp [baseAt]⟩
      funext j
      simp only [baseAt, dite_eq_right j.property]
    right_inv := by
      rintro ⟨a,s,v⟩
      simp only [Prod.mk.injEq, and_true]
      funext j
      by_cases hj : j = k <;> simp [baseAt,hj] }
  continuous_toFun := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro j
      by_cases hj : j = k
      · simpa only [baseAt, dite_eq_left hj, Function.comp_def] using
          (continuous_fst.comp continuous_snd : Continuous (fun p :
            Outside k × (Base × ((ℕ → ℕ) × (ℕ → ℕ))) => p.2.1))
      · simpa only [baseAt, dite_eq_right hj, Function.comp_def] using
          (continuous_apply (⟨j,hj⟩ : OffRows k)).comp (continuous_fst.comp continuous_fst :
            Continuous (fun p : Outside k × (Base × ((ℕ → ℕ) × (ℕ → ℕ))) => p.1.1))
    · exact (continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)
  continuous_invFun := ((continuous_pi fun j => (continuous_apply j.val).comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd)).prodMk
      (((continuous_apply k).comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))

theorem choice_full_at {A : Type*} [TopologicalSpace A] (k : ℕ) (p : PairInputs k A) :
    fullChoice k false p k = p.2.1 ∧ fullChoice k true p k = p.2.2 := by
  constructor <;> funext d <;>
    change (if _h : k = k then _ else _) = _ <;> simp

def rowExperiment (k : ℕ) (o : Outside k) (a : Base) (s : ℕ → ℕ) : MarkedRows :=
  naturalRows (baseAt k o a) (fullChoice k false (o.2,s,s))

theorem rowExperiment_at (k : ℕ) (o : Outside k) (a : Base) (s : ℕ → ℕ) :
    rowExperiment k o a s k = naturalMarked a s := by
  change naturalMarked (baseAt k o a k) (fullChoice k false (o.2,s,s) k) = _
  rw [(choice_full_at k (o.2,s,s)).1]
  simp only [baseAt, dite_true]

theorem rowExperiment_off (k : ℕ) (o : Outside k) (a b : Base) (s t : ℕ → ℕ)
    (j : ℕ) (hj : j ≠ k) : rowExperiment k o a s j = rowExperiment k o b t j := by
  simp only [rowExperiment, naturalRows, baseAt, dite_eq_right hj]
  congr 1
  funext d
  change (if h : j = k then s d else o.2 ⟨(j,d),h⟩) =
    (if h : j = k then t d else o.2 ⟨(j,d),h⟩)
  simp only [dite_eq_right hj]

theorem pairPlacement_iff {Y : Type*} (G : Y → Y → Prop) (g : MarkedRows → Y)
    (k : ℕ) (o : Outside k) (a : Base) (s t : ℕ → ℕ) :
    pairPlacement k (o,a,s,t) ∈ PairAgreement G g k ↔
      G (g (rowExperiment k o a s)) (g (rowExperiment k o a t)) := by
  have h (b : Bool) : fullChoice k b (o.2,s,t) =
      fullChoice k false (o.2,if b then t else s, if b then t else s) := by
    funext j d
    cases b <;> by_cases hj : j = k <;> simp [fullChoice,splitCells,hj]
  change G (g (naturalRows (baseAt k o a) (fullChoice k false (o.2,s,t))))
    (g (naturalRows (baseAt k o a) (fullChoice k true (o.2,s,t)))) ↔ _
  rw [h false, h true]
  rfl

theorem measurable_rowExperiment (k : ℕ) (o : Outside k) :
    Measurable (fun p : Base × (ℕ → ℕ) => rowExperiment k o p.1 p.2) := by
  have hB : Measurable (baseAt k o) := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases hj : j = k
    · simpa only [baseAt,dite_eq_left hj, Function.id_def] using (measurable_id : Measurable (id : Base → Base))
    · simpa only [baseAt,dite_eq_right hj] using
        (measurable_const : Measurable (fun _ : Base => o.1 ⟨j,hj⟩))
  exact measurable_naturalRows.comp ((hB.comp measurable_fst).prodMk
    ((continuous_fullChoice k false).measurable.comp (measurable_const.prodMk
      (measurable_snd.prodMk measurable_snd))))

theorem rowExperiment_eventual (k : ℕ) (o : Outside k) (a : Base) {s t : ℕ → ℕ}
    (h : MarkedRoster.eventuallyEqual s t) :
    ∀ j, T (rowExperiment k o a s j) (rowExperiment k o a t j) := by
  intro j
  by_cases hj : j = k
  · subst j
    simpa only [rowExperiment_at] using naturalMarked_eventual (a := a) h
  · rw [rowExperiment_off k o a a s t j hj]

#print axioms index_zero_one
#print axioms exists_open_residual_sections
#print axioms pairPlacement_iff
end InvariantsUniversality.MarkedFreeze

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory
open MarkedRoster (Base Marked T sameBase)
open scoped Topology

theorem secondCountableRow : SecondCountableTopology MarkedRoster.Row :=
  (Topology.IsInducing.subtypeVal (t := {a : ℕ → ℕ → Bool | Injective a})).secondCountableTopology

theorem rowExperiment_section_zero_one {Y : Type*} [MeasurableSpace Y]
    (G : Y → Y → Prop) (hG : Equivalence G)
    (hGB : MeasurableSet {p : Y × Y | G p.1 p.2}) (g : MarkedRows → Y) (hg : Measurable g)
    (hHom : ∀ p q : MarkedRows, (∀ r, T (p r) (q r)) → G (g p) (g q))
    (k : ℕ) (o : Outside k) (a : Base) :
    IsMeagre {p : (ℕ → ℕ) × (ℕ → ℕ) |
      G (g (rowExperiment k o a p.1)) (g (rowExperiment k o a p.2))} ∨
    {p : (ℕ → ℕ) × (ℕ → ℕ) |
      G (g (rowExperiment k o a p.1)) (g (rowExperiment k o a p.2))} ∈
      residual ((ℕ → ℕ) × (ℕ → ℕ)) := by
  let S := {p : (ℕ → ℕ) × (ℕ → ℕ) |
    G (g (rowExperiment k o a p.1)) (g (rowExperiment k o a p.2))}
  have hMap : Measurable (fun x : ℕ → ℕ => g (rowExperiment k o a x)) :=
    hg.comp ((measurable_rowExperiment k o).comp (measurable_const.prodMk measurable_id))
  have mS : MeasurableSet S :=
    hGB.preimage ((hMap.comp measurable_fst).prodMk (hMap.comp measurable_snd))
  let e := (joinPi ℕ ℕ ℕ).symm
  have hr := index_zero_one (mS.baireMeasurableSet.preimage e.continuous e.isOpenMap)
      (fun x y h => ?_)
  · rcases hr with hm | hr
    · exact Or.inl ((isMeagre_preimage_homeo_iff e S).mp hm)
    · right
      have h' : IsMeagre (e ⁻¹' Sᶜ) := by simpa only [preimage_compl, IsMeagre, compl_compl] using hr
      simpa only [IsMeagre, compl_compl] using (isMeagre_preimage_homeo_iff e Sᶜ).mp h'
  · obtain ⟨n,hn⟩ := h
    have he (b : Bool) : MarkedRoster.eventuallyEqual
        (if b then (e x).2 else (e x).1) (if b then (e y).2 else (e y).1) := by
      cases b
      · exact ⟨n,fun i hi => congrArg Prod.fst (hn i hi)⟩
      · exact ⟨n,fun i hi => congrArg Prod.snd (hn i hi)⟩
    have hL := hHom _ _ (rowExperiment_eventual k o a (he false))
    have hR := hHom _ _ (rowExperiment_eventual k o a (he true))
    exact ⟨fun h => hG.trans (hG.symm hL) (hG.trans h hR),
      fun h => hG.trans hL (hG.trans h (hG.symm hR))⟩

theorem exists_fixed_outside_and_index {Y : Type*} [MeasurableSpace Y]
    (G : Y → Y → Prop) (hG : Equivalence G)
    (hGB : MeasurableSet {p : Y × Y | G p.1 p.2}) (g : MarkedRows → Y) (hg : Measurable g)
    (hHom : ∀ p q : MarkedRows, (∀ r, T (p r) (q r)) → G (g p) (g q))
    (k : ℕ) (hPos : ¬ IsMeagre (PairAgreement G g k)) :
    ∃ (o : Outside k) (s : ℕ → ℕ) (A : Set Base), MeasurableSet A ∧ ¬ IsMeagre A ∧
      ∀ a ∈ A, ∀ᶠ t in residual (ℕ → ℕ),
        G (g (rowExperiment k o a s)) (g (rowExperiment k o a t)) := by
  let : SecondCountableTopology MarkedRoster.Row := secondCountableRow
  let : SecondCountableTopology Base := (inferInstance : SecondCountableTopology (ℕ → MarkedRoster.Row))
  let : BorelSpace MarkedRoster.Row := inferInstance
  let : BorelSpace Base := (inferInstance : BorelSpace (ℕ → MarkedRoster.Row))
  let : BorelSpace Bases := (inferInstance : BorelSpace (ℕ → Base))
  let : Countable (OffCells k) := Subtype.val_injective.countable
  let : BorelSpace (OffCells k → ℕ) := inferInstance
  let : BorelSpace (PairInputs k ℕ) :=
    (inferInstance : BorelSpace ((OffCells k → ℕ) × ((ℕ → ℕ) × (ℕ → ℕ))))
  let : BaireSpace Base := MarkedRoster.baire_base
  let S := (pairPlacement k) ⁻¹' PairAgreement G g k
  have hS : ¬ IsMeagre S := fun h =>
    hPos ((isMeagre_preimage_homeo_iff (pairPlacement k) _).mp h)
  have hSB : BaireMeasurableSet S := (pairAgreement_borel hGB hg k).baireMeasurableSet.preimage
      (pairPlacement k).continuous (pairPlacement k).isOpenMap
  have hf := (frequently_curry_iff (fun p => p ∈ S)).mp (hSB.frequently_curry_of_not_isMeagre hS)
  obtain ⟨o, ho⟩ := hf.exists
  let P := {p : Base × ((ℕ → ℕ) × (ℕ → ℕ)) |
    G (g (rowExperiment k o p.1 p.2.1)) (g (rowExperiment k o p.1 p.2.2))}
  have hP : ¬ IsMeagre P := by
    intro hm
    apply ho
    filter_upwards [hm] with p hp h
    exact hp ((pairPlacement_iff G g k o p.1 p.2.1 p.2.2).mp h)
  have hMeas (b : Bool) : Measurable (fun p : Base × ((ℕ → ℕ) × (ℕ → ℕ)) =>
      g (rowExperiment k o p.1 (if b then p.2.2 else p.2.1))) := by
    cases b
    · exact hg.comp ((measurable_rowExperiment k o).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    · exact hg.comp ((measurable_rowExperiment k o).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hPB : MeasurableSet P := hGB.preimage ((hMeas false).prodMk (hMeas true))
  obtain ⟨U,hU,hUne,hUres⟩ := exists_open_residual_sections hPB.baireMeasurableSet hP
    (rowExperiment_section_zero_one G hG hGB g hg hHom k o)
  let V := {p : Base × (ℕ → ℕ) | p.1 ∈ U →
    ∀ᶠ t in residual (ℕ → ℕ), G (g (rowExperiment k o p.1 p.2)) (g (rowExperiment k o p.1 t))}
  let W := {p : (Base × (ℕ → ℕ)) × (ℕ → ℕ) | p.1.1 ∈ U →
    G (g (rowExperiment k o p.1.1 p.1.2)) (g (rowExperiment k o p.1.1 p.2))}
  have hW : MeasurableSet W := by
    have hL : Measurable (fun p : (Base × (ℕ → ℕ)) × (ℕ → ℕ) =>
        g (rowExperiment k o p.1.1 p.1.2)) :=
      hg.comp ((measurable_rowExperiment k o).comp measurable_fst)
    have hR : Measurable (fun p : (Base × (ℕ → ℕ)) × (ℕ → ℕ) =>
        g (rowExperiment k o p.1.1 p.2)) :=
      hg.comp ((measurable_rowExperiment k o).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    rw [show W = (((fun p : (Base × (ℕ → ℕ)) × (ℕ → ℕ) => p.1.1) ⁻¹' U)ᶜ ∪
      (fun p : (Base × (ℕ → ℕ)) × (ℕ → ℕ) =>
        (g (rowExperiment k o p.1.1 p.1.2),g (rowExperiment k o p.1.1 p.2))) ⁻¹'
          {p : Y × Y | G p.1 p.2}) by
      ext p
      exact imp_iff_not_or]
    exact ((hU.measurableSet.preimage (measurable_fst.comp measurable_fst)).compl).union
      (hGB.preimage (hL.prodMk hR))
  have hWres : W ∈ residual ((Base × (ℕ → ℕ)) × (ℕ → ℕ)) := by
    let e := Homeomorph.prodAssoc Base (ℕ → ℕ) (ℕ → ℕ)
    let W' := {p : Base × ((ℕ → ℕ) × (ℕ → ℕ)) | p.1 ∈ U → p ∈ P}
    have hW'B : MeasurableSet W' := by
      rw [show W' = (Prod.fst ⁻¹' U)ᶜ ∪ P by ext p; exact imp_iff_not_or]
      exact (hU.measurableSet.preimage measurable_fst).compl.union hPB
    have hW' : W' ∈ residual (Base × ((ℕ → ℕ) × (ℕ → ℕ))) :=
      (BaireMeasurableSet.eventually_eventually_left_iff_mem_residual hW'B.baireMeasurableSet).mp
      (hUres.mono fun a ha => by
        by_cases h : a ∈ U
        · exact (ha h).mono fun _ hp _ => hp
        · exact Eventually.of_forall fun _ h' => (h h').elim)
    have hc : IsMeagre W'ᶜ := by simpa only [IsMeagre, compl_compl] using hW'
    have h := hc.preimage_of_isOpenMap e.continuous e.isOpenMap
    have hEq : e ⁻¹' W' = W := rfl
    simpa only [IsMeagre,preimage_compl,compl_compl,hEq] using h
  have hV : V ∈ residual (Base × (ℕ → ℕ)) := by
    filter_upwards [TauCeti.eventually_eventually_left_of_mem_residual hWres] with p hp hpu
    exact hp.mono fun t ht => ht hpu
  have hVBP : BaireMeasurableSet V := by
    have hE : V =ᵇ (univ : Set (Base × (ℕ → ℕ))) := by
      rw [eventuallyEqSet_iff]
      filter_upwards [hV] with p hp
      exact ⟨fun _ => mem_univ _,fun _ => hp⟩
    exact isOpen_univ.baireMeasurableSet.congr hE.symm
  have hs := hVBP.eventually_eventually_swap.mp (TauCeti.eventually_eventually_left_of_mem_residual hV)
  let : Nonempty (ℕ → ℕ) := ⟨fun _ => 0⟩
  obtain ⟨s,hs⟩ := (dense_of_mem_residual hs).nonempty
  obtain ⟨C,hC,hCG,hCd⟩ := mem_residual.mp hs
  refine ⟨o,s,U ∩ C,hU.measurableSet.inter hCG.measurableSet,?_ ,?_⟩
  · intro h
    have hh : (U ∩ C)ᶜ ∈ residual Base := h
    have hCres := residual_of_dense_Gδ hCG hCd
    obtain ⟨a,⟨haC,haBad⟩,haU⟩ :=
      (dense_of_mem_residual (inter_mem hCres hh)).exists_mem_open hU hUne
    exact haBad ⟨haU,haC⟩
  · intro a ha
    exact hC ha.2 ha.1

#print axioms exists_fixed_outside_and_index
end InvariantsUniversality.MarkedFreeze

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory
open MarkedRoster (Base Marked T sameBase HeadT headMarked)
open EPiToken (EPiDomain epi)
open JPCube (Cantor)
open scoped Topology

noncomputable def indexMatch (p : ℕ → Equiv.Perm ℕ) : (ℕ → ℕ) ≃ₜ (ℕ → ℕ) where
  toEquiv := Equiv.piCongrRight p
  continuous_toFun := continuous_pi fun i => (continuous_of_discreteTopology (f := p i)).comp
    (continuous_apply i)
  continuous_invFun := continuous_pi fun i =>
    (continuous_of_discreteTopology (f := (p i).symm)).comp (continuous_apply i)

theorem residual_rowExperiments_agree {Y : Type*} (G : Y → Y → Prop) (hG : Equivalence G)
    (g : MarkedRows → Y)
    (hHom : ∀ p q : MarkedRows, (∀ r, T (p r) (q r)) → G (g p) (g q))
    (k : ℕ) (o : Outside k) (s : ℕ → ℕ) {a b : Base} (hab : sameBase a b)
    (ha : ∀ᶠ t in residual (ℕ → ℕ), G (g (rowExperiment k o a s)) (g (rowExperiment k o a t)))
    (hb : ∀ᶠ t in residual (ℕ → ℕ), G (g (rowExperiment k o b s)) (g (rowExperiment k o b t))) :
    G (g (rowExperiment k o a s)) (g (rowExperiment k o b s)) := by
  choose p hp using fun i => (MarkedRoster.row_comparison_exact (a i) (b i)).mp (hab i)
  let e := indexMatch p
  let A := {t | G (g (rowExperiment k o a s)) (g (rowExperiment k o a t))}
  have hm : IsMeagre Aᶜ := by simpa only [IsMeagre,compl_compl] using
    (show A ∈ residual (ℕ → ℕ) from ha)
  have hpull : ∀ᶠ t in residual (ℕ → ℕ),
      G (g (rowExperiment k o a s)) (g (rowExperiment k o a (e t))) := by
    have h := hm.preimage_of_isOpenMap e.continuous e.isOpenMap
    change e ⁻¹' A ∈ residual (ℕ → ℕ)
    simpa only [IsMeagre,preimage_compl,compl_compl] using h
  let : Nonempty (ℕ → ℕ) := ⟨fun _ => 0⟩
  obtain ⟨t,ht⟩ := (dense_of_mem_residual (hpull.and hb)).nonempty
  have hM : ∀ r, T (rowExperiment k o a (e t) r) (rowExperiment k o b t r) := by
    intro r
    by_cases hr : r = k
    · subst r
      rw [rowExperiment_at, rowExperiment_at]
      exact ⟨hab,0,fun i _ => (hp i).2 (t i)⟩
    · rw [rowExperiment_off k o a b (e t) t r hr]
  exact hG.trans ht.1 (hG.trans (hHom _ _ hM) (hG.symm ht.2))

noncomputable def headPerm (s : ℕ → ℕ) : Base ≃ₜ Base :=
  Homeomorph.piCongrRight fun i => MarkedRoster.rowPermHomeo (Equiv.swap 0 (s i))

theorem naturalMarked_to_head (a : Base) (s : ℕ → ℕ) :
    T (naturalMarked a s) (headMarked (headPerm s a)) := by
  have he : MarkedRoster.moveMarkToHead (naturalMarked a s) = headPerm s a := by
    funext i
    have hi : MarkedRoster.markIndex (naturalMarked a s) i = s i :=
      (a i).property (MarkedRoster.markIndex_spec (naturalMarked a s) i)
    change MarkedRoster.rowPermHomeo (Equiv.swap 0
      (MarkedRoster.markIndex (naturalMarked a s) i)) (a i) =
        MarkedRoster.rowPermHomeo (Equiv.swap 0 (s i)) (a i)
    rw [hi]
  rw [← he]
  exact MarkedRoster.moveMarkToHead_is_equivalent _

/-- Lemma 9.4.5 (mr:freeze): the countable product of the actual marked-roster
relation cannot reduce to F × G if F reduces to EΠ and E₃ does not reduce to G. -/
theorem marked_countable_product_not_prod
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (F : Setoid X) (G : Setoid Y) (hGB : MeasurableSet {p : Y × Y | G p.1 p.2})
    (hF : ∃ e : X → EPiDomain Cantor, Measurable e ∧ ∀ x y, F x y ↔ epi (e x) (e y))
    (hG : ¬ ∃ e : Matrix → Y, Measurable e ∧ ∀ x y, CubeTrace.E3 x y ↔ G (e x) (e y)) :
    ¬ ∃ v : MarkedRows → X × Y, Measurable v ∧ ∀ p q,
      (∀ r, T (p r) (q r)) ↔ F (v p).1 (v q).1 ∧ G (v p).2 (v q).2 := by
  rintro ⟨v,hv,hRed⟩
  let g := Prod.snd ∘ v
  have hg : Measurable g := measurable_snd.comp hv
  have hHom (p q : MarkedRows) (h : ∀ r, T (p r) (q r)) : G (g p) (g q) :=
    ((hRed p q).mp h).2
  obtain ⟨k,hk⟩ := exists_nonmeagre_pairAgreement G G.iseqv hGB g hg hHom hG
  obtain ⟨o,s,A,hAB,hA,hRes⟩ :=
    exists_fixed_outside_and_index G G.iseqv hGB g hg hHom k hk
  let : SecondCountableTopology MarkedRoster.Row := secondCountableRow
  let : BorelSpace MarkedRoster.Row := inferInstance
  let : BorelSpace Base := (inferInstance : BorelSpace (ℕ → MarkedRoster.Row))
  let eH := headPerm s
  let D := eH.symm ⁻¹' A
  have hDB : MeasurableSet D := hAB.preimage eH.symm.continuous.measurable
  have hDP : ¬ IsMeagre D := fun h => hA ((isMeagre_preimage_homeo_iff eH.symm A).mp h)
  let src : D → Base := fun a => eH.symm a.val
  let exp : D → MarkedRows := fun a => rowExperiment k o (src a) s
  have hsrc : Measurable src := eH.symm.continuous.measurable.comp measurable_subtype_coe
  have hExp : Measurable exp :=
    (measurable_rowExperiment k o).comp (hsrc.prodMk measurable_const)
  have hE (a b : D) : HeadT a.val b.val ↔ T (naturalMarked (src a) s) (naturalMarked (src b) s) := by
    have ha : T (naturalMarked (src a) s) (headMarked a.val) := by
      have h := naturalMarked_to_head (src a) s
      have hs : headPerm s (src a) = a.val := eH.apply_symm_apply _
      rwa [hs] at h
    have hb : T (naturalMarked (src b) s) (headMarked b.val) := by
      have h := naturalMarked_to_head (src b) s
      have hs : headPerm s (src b) = b.val := eH.apply_symm_apply _
      rwa [hs] at h
    exact ⟨fun h => T.iseqv.trans ha (T.iseqv.trans h (T.iseqv.symm hb)),
      fun h => T.iseqv.trans (T.iseqv.symm ha) (T.iseqv.trans h hb)⟩
  have hR (a b : D) : HeadT a.val b.val ↔ sameBase (src a) (src b) ∧ F (v (exp a)).1 (v (exp b)).1 := by
    constructor
    · intro h
      have hT := (hE a b).mp h
      refine ⟨hT.1,((hRed _ _).mp ?_).1⟩
      intro r
      by_cases hr : r = k
      · subst r
        simpa only [exp,rowExperiment_at] using hT
      · change T (rowExperiment k o (src a) s r) (rowExperiment k o (src b) s r)
        rw [rowExperiment_off k o _ _ _ _ r hr]
    · rintro ⟨hB,hF⟩
      have hGG : G (g (exp a)) (g (exp b)) :=
        residual_rowExperiments_agree G G.iseqv g hHom k o s hB
          (hRes (src a) a.property) (hRes (src b) b.property)
      have hT := ((hRed (exp a) (exp b)).mpr ⟨hF,hGG⟩) k
      exact (hE a b).mpr (by simpa only [exp,rowExperiment_at] using hT)
  obtain ⟨r,hr,_,hrR⟩ := MarkedRoster.exists_embedding_base_to_EThree
  obtain ⟨u,hu,huR⟩ := MarkedRoster.exists_reduction_eThree_to_epi
  obtain ⟨f,hf,hfR⟩ := hF
  obtain ⟨⟨merge,hm,hmR⟩,_⟩ := EPiProduct.epi_binary_bireductions
  let out : D → EPiDomain Cantor := fun a => merge (u (r (src a)), f (v (exp a)).1)
  have hout : Measurable out := hm.comp (((hu.comp hr).comp hsrc).prodMk
    ((hf.comp measurable_fst).comp (hv.comp hExp)))
  apply FreshMarked.marked_head_not_epi_on_nonmeagre D hDB hDP
  refine ⟨out,hout,fun a b => (hR a b).trans ?_⟩
  exact (and_congr ((hrR _ _).trans (huR _ _)) (hfR _ _)).trans
    (hmR (u (r (src a)), f (v (exp a)).1) (u (r (src b)), f (v (exp b)).1))

#print axioms residual_rowExperiments_agree
#print axioms marked_countable_product_not_prod
end InvariantsUniversality.MarkedFreeze

module

public import CompactRectangles

@[expose] public section

open Set Function Filter Topology TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.CompactProduct

abbrev Tail (X : ℕ → Type) (n : ℕ) := (i : {i : ℕ // n ≤ i}) → X i.val

namespace Tail

def removeHead {X : ℕ → Type} {n : ℕ} (a : Tail X n) : Tail X (n+1) :=
  fun i => a ⟨i.val,(Nat.le_succ n).trans i.property⟩

def first {X : ℕ → Type} {n : ℕ} (a : Tail X n) : X n := a ⟨n,le_rfl⟩

def addHead {X : ℕ → Type} {n : ℕ} (x : X n) (a : Tail X (n+1)) : Tail X n :=
  fun i => if h : i.val = n then h.symm ▸ x else a ⟨i.val,by have := i.property; omega⟩

theorem first_addHead {X : ℕ → Type} {n : ℕ} (x : X n) (a : Tail X (n+1)) :
    first (addHead x a) = x := by simp [first,addHead]

theorem removeHead_addHead {X : ℕ → Type} {n : ℕ} (x : X n) (a : Tail X (n+1)) :
    removeHead (addHead x a) = a := by
  funext i
  have hi : i.val ≠ n := by have := i.property; omega
  simp [removeHead,addHead,hi]

theorem addHead_removeHead {X : ℕ → Type} {n : ℕ} (a : Tail X n) :
    addHead (first a) (removeHead a) = a := by
  funext i
  rcases i with ⟨i,hi⟩
  by_cases he : i = n
  · subst i
    simp [addHead,first]
  · simp [addHead,removeHead,he]

theorem continuous_addHead {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] (n : ℕ) :
    Continuous (fun p : X n × Tail X (n+1) => addHead p.1 p.2) := by
  apply continuous_pi
  rintro ⟨i,hi⟩
  by_cases h : i = n
  · subst i
    simpa [addHead] using (continuous_fst : Continuous (fun p : X n × Tail X (n+1) => p.1))
  · have hj : n+1 ≤ i := by omega
    have hc : Continuous (fun p : X n × Tail X (n+1) => p.2 ⟨i,hj⟩) :=
      (continuous_apply (⟨i,hj⟩ : {j : ℕ // n+1 ≤ j})).comp
        (continuous_snd : Continuous (fun p : X n × Tail X (n+1) => p.2))
    simpa [addHead,h] using hc

def split {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] (n : ℕ) :
    X n × Tail X (n+1) ≃ₜ Tail X n where
  toEquiv :=
    { toFun := fun p => addHead p.1 p.2
      invFun := fun a => (first a,removeHead a)
      left_inv := fun _ => Prod.ext (first_addHead _ _) (removeHead_addHead _ _)
      right_inv := addHead_removeHead }
  continuous_toFun := continuous_addHead n
  continuous_invFun := (continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)

def restrict {X : ℕ → Type} {n m : ℕ} (h : n ≤ m) (a : Tail X n) : Tail X m :=
  fun i => a ⟨i.val,h.trans i.property⟩

def all {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] : (∀ i, X i) ≃ₜ Tail X 0 where
  toEquiv := {
    toFun := fun a i => a i.val
    invFun := fun a i => a ⟨i,Nat.zero_le i⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  continuous_toFun := continuous_pi fun i => continuous_apply i.val
  continuous_invFun := continuous_pi fun i => continuous_apply (⟨i,Nat.zero_le i⟩ : {j : ℕ // 0 ≤ j})

theorem all_apply {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] (a : ∀ i, X i)
    (i : {i : ℕ // 0 ≤ i}) : all a i = a i.val := rfl

theorem all_surjective {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] :
    Surjective (all (X := X)) := all.surjective

end Tail

open CompactRectangles

def ambientCandidate {X : Type*} [TopologicalSpace X] {V : Set X} (K : Candidate V) : Candidate X :=
  ⟨Subtype.val '' K.val,K.property.1.image continuous_subtype_val,K.property.2.image _⟩

def LocallyCofinal {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (P : Candidate X → Prop) : Prop :=
  ∀ V : Set X, IsOpen V → V.Nonempty →
    ∀ D : Set V, MeasurableSet D → D ∈ residual V →
      ∃ K : Candidate V, P (ambientCandidate K) ∧ K.val ⊆ D

structure TailTests (X : ℕ → Type) [∀ i, TopologicalSpace (X i)] (n : ℕ) where
  live : Set (Tail X n)
  live_open : IsOpen live
  live_nonempty : live.Nonempty
  test : ℕ → Set (Tail X n)
  test_open : ∀ m, IsOpen (test m)
  test_dense : ∀ m, Dense (Subtype.val ⁻¹' test m : Set live)

structure NextTail {X : ℕ → Type} [∀ i, TopologicalSpace (X i)]
    {n : ℕ} (P : Candidate (X n) → Prop) (T : TailTests X n) where
  K : Candidate (X n)
  good : P K
  next : TailTests X (n+1)
  passes : ∀ a ∈ K.val, ∀ z ∈ next.live, Tail.addHead a z ∈ T.live
  closedPass : closure ((fun p : X n × Tail X (n+1) => Tail.addHead p.1 p.2) ''
    (K.val ×ˢ next.live)) ⊆ T.test n
  inherited : ∀ m a z, a ∈ K.val → z ∈ next.test m → Tail.addHead a z ∈ T.test m

theorem open_box_with_closed_subset {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [RegularSpace A] [RegularSpace B]
    {O : Set (A×B)} (ho : IsOpen O) (hne : O.Nonempty) :
    ∃ V : Set A, ∃ W : Set B, IsOpen V ∧ IsOpen W ∧ V.Nonempty ∧ W.Nonempty ∧
      closure V ×ˢ closure W ⊆ O := by
  obtain ⟨⟨a,b⟩,h⟩ := hne
  obtain ⟨U,Z,hU,hZ,ha,hb,hs⟩ := isOpen_prod_iff.mp ho a b h
  obtain ⟨V,⟨haV,hV⟩,hVU⟩ := (hasBasis_opens_closure a).mem_iff.mp (hU.mem_nhds ha)
  obtain ⟨W,⟨hbW,hW⟩,hWZ⟩ := (hasBasis_opens_closure b).mem_iff.mp (hZ.mem_nhds hb)
  exact ⟨V,W,hV,hW,⟨a,haV⟩,⟨b,hbW⟩,fun p hp => hs ⟨hVU hp.1,hWZ hp.2⟩⟩

theorem tube_test_open {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {K : Set A} (hK : IsCompact K)
    {U : Set (A×B)} (hU : IsOpen U) : IsOpen {z | ∀ a ∈ K, (a,z) ∈ U} := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have hs : K ×ˢ ({z} : Set B) ⊆ U := by
    rintro ⟨a,z'⟩ ⟨ha,hz'⟩
    obtain rfl := hz'
    exact hz a ha
  obtain ⟨A,B,_,hB,hKA,hzB,hAB⟩ := generalized_tube_lemma hK isCompact_singleton hU hs
  exact mem_of_superset (hB.mem_nhds (hzB (mem_singleton _))) (fun q hq a ha => hAB ⟨hKA ha,hq⟩)

theorem exists_nextTail {X : ℕ → Type}
    [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {n : ℕ} {P : Candidate (X n) → Prop} (hP : LocallyCofinal P) (T : TailTests X n) :
    Nonempty (NextTail P T) := by
  classical
  let e := Tail.split (X := X) n
  have hex : (T.live ∩ T.test n).Nonempty := by
    obtain ⟨z,hz,_⟩ := (T.test_dense n).exists_mem_open isOpen_univ
      (⟨⟨T.live_nonempty.some,T.live_nonempty.some_mem⟩,mem_univ _⟩ : (univ : Set T.live).Nonempty)
    exact ⟨z.val,z.property,hz⟩
  have hn : (e ⁻¹' (T.live ∩ T.test n)).Nonempty := hex.preimage e.surjective
  obtain ⟨V,W,hV,hW,hVn,hWn,hVW⟩ := open_box_with_closed_subset
    ((T.live_open.inter (T.test_open _)).preimage e.continuous) hn
  let f (p : W × V) : Tail X n := e (p.2.val,p.1.val)
  have hf : Continuous f := e.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk
    (continuous_subtype_val.comp continuous_fst))
  have hsub (p : W × V) : f p ∈ T.live := (hVW ⟨subset_closure p.2.property,subset_closure p.1.property⟩).1
  let g (p : W × V) : T.live := ⟨f p,hsub p⟩
  have hgO : IsOpenMap g := by
    have hr : IsOpenMap (fun p : W × V => (p.2.val,p.1.val)) :=
      (hV.isOpenEmbedding_subtypeVal.isOpenMap.prodMap hW.isOpenEmbedding_subtypeVal.isOpenMap).comp
        (Homeomorph.prodComm W V).isOpenMap
    intro O hO
    have heq : g '' O = Subtype.val ⁻¹' (f '' O) := by
      ext q
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨p,hp,rfl⟩
      · rintro ⟨p,hp,he⟩
        exact ⟨p,hp,Subtype.ext he⟩
    rw [heq]
    exact (e.isOpenMap.comp hr _ hO).preimage continuous_subtype_val
  let H (m : ℕ) : Set (W × V) := f ⁻¹' T.test m
  have hH (m) : IsOpen (H m) := (T.test_open m).preimage hf
  have hHD (m) : Dense (H m) := (T.test_dense m).preimage hgO
  have hD : (⋂ m : ℕ, H m) ∈ residual (W × V) := by
    change ∀ᵇ p : W × V, p ∈ ⋂ m, H m
    simp only [mem_iInter]
    exact eventually_countable_forall.mpr (fun m => residual_of_dense_open (hH m) (hHD m))
  let _ : PolishSpace V := hV.polishSpace
  let _ : PolishSpace W := hW.polishSpace
  obtain ⟨Kv,hK,hgood⟩ := comeagre_sections_choose_compact hD
    (fun K : Candidate V => P (ambientCandidate K)) (hP V hV hVn)
  let K := ambientCandidate Kv
  let R (m : ℕ) : Set (Tail X (n+1)) := {z | ∀ a ∈ K.val, Tail.addHead a z ∈ T.test m}
  have hRo (m) : IsOpen (R m) := tube_test_open K.property.1
    ((T.test_open m).preimage e.continuous)
  have hRd (m) : Dense (Subtype.val ⁻¹' R m : Set W) := by
    apply dense_of_mem_residual
    filter_upwards [hgood] with w hw
    intro a ha
    obtain ⟨v,hv,rfl⟩ := ha
    exact mem_iInter.mp (hw v hv) m
  refine ⟨⟨K,hK,⟨W,hW,hWn,R,hRo,hRd⟩,?_ ,?_ ,?_⟩⟩
  · intro a ha z hz
    obtain ⟨v,_,rfl⟩ := ha
    have hz' : z ∈ W := hz
    have hpair : (v.val,z) ∈ closure V ×ˢ closure W := ⟨subset_closure v.property,subset_closure hz'⟩
    exact (hVW hpair).1
  · have hKV : K.val ⊆ V := fun _ ⟨v,_,he⟩ => he ▸ v.property
    have hsub : e '' (K.val ×ˢ W) ⊆ e '' (closure V ×ˢ closure W) :=
      image_mono (fun p hp => ⟨subset_closure (hKV hp.1),subset_closure hp.2⟩)
    have hclosed : IsClosed (e '' (closure V ×ˢ closure W)) :=
      e.isClosedMap _ (isClosed_closure.prod isClosed_closure)
    apply (closure_minimal hsub hclosed).trans
    intro z hz
    obtain ⟨p,hp,he⟩ := hz
    rw [← he]
    exact (hVW hp).2
  · exact fun m a z ha hz => hz a ha

namespace Tail

def fromArray {X : ℕ → Type} (n : ℕ) (a : ∀ i, X i) : Tail X n :=
  fun i => a i.val

def approximation {X : ℕ → Type} (a : ∀ i, X i) (n m : ℕ) (z : Tail X m) : Tail X n :=
  fun i => if h : i.val < m then a i.val else z ⟨i.val,le_of_not_gt h⟩

theorem approximation_self {X : ℕ → Type} (a : ∀ i, X i) (m : ℕ) (z : Tail X m) :
    approximation a m m z = z := by
  funext i
  have hi : ¬ i.val < m := Nat.not_lt_of_le i.property
  simp [approximation,hi]

theorem approximation_step {X : ℕ → Type} (a : ∀ i, X i) {n m : ℕ} (h : n < m) (z : Tail X m) :
    addHead (a n) (approximation a (n+1) m z) = approximation a n m z := by
  funext i
  rcases i with ⟨i,hi⟩
  by_cases he : i = n
  · subst i
    simp [addHead,approximation,h]
  · simp [addHead,approximation,he]

theorem fromArray_step {X : ℕ → Type} (a : ∀ i, X i) (n : ℕ) :
    addHead (a n) (fromArray (n+1) a) = fromArray n a := by
  funext i
  rcases i with ⟨i,hi⟩
  by_cases he : i = n
  · subst i; simp [addHead,fromArray]
  · simp [addHead,fromArray,he]

end Tail

structure ChainData (X : ℕ → Type) [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)] where
  good : (i : ℕ) → Candidate (X i) → Prop
  cofinal : ∀ i, LocallyCofinal (good i)
  start : TailTests X 0

namespace ChainData

variable {X : ℕ → Type}
variable [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
variable [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

noncomputable def tests (D : ChainData X) : (n : ℕ) → TailTests X n
  | 0 => D.start
  | n+1 => (Classical.choice (exists_nextTail (D.cofinal n) (D.tests n))).next

noncomputable def step (D : ChainData X) (n : ℕ) : NextTail (D.good n) (D.tests n) :=
  Classical.choice (exists_nextTail (D.cofinal n) (D.tests n))

@[simp] theorem step_next (D : ChainData X) (n : ℕ) : (D.step n).next = D.tests (n+1) := rfl

noncomputable def boxes (D : ChainData X) (n : ℕ) : Candidate (X n) := (D.step n).K

theorem approx_in_live (D : ChainData X) (a : ∀ i, X i) (ha : ∀ i, a i ∈ (D.boxes i).val)
    {n m : ℕ} (hnm : n ≤ m) {z : Tail X m} (hz : z ∈ (D.tests m).live) :
    Tail.approximation a n m z ∈ (D.tests n).live := by
  rcases eq_or_lt_of_le hnm with rfl | hm
  · rwa [Tail.approximation_self]
  · rw [← Tail.approximation_step a hm]
    apply (D.step n).passes (a n) (ha n)
    exact approx_in_live D a ha (Nat.succ_le_of_lt hm) hz
termination_by m-n
decreasing_by omega

theorem own_test (D : ChainData X) (a : ∀ i, X i) (ha : ∀ i, a i ∈ (D.boxes i).val)
    (n : ℕ) : Tail.fromArray n a ∈ (D.tests n).test n := by
  apply (D.step n).closedPass
  refine mem_closure_iff.mpr fun O hO hx => ?_
  obtain ⟨F,V,hV,hsub⟩ := isOpen_pi_iff.mp hO (Tail.fromArray n a) hx
  let m := max (n+1) ((F.sup Subtype.val)+1)
  obtain ⟨z,hz⟩ := (D.tests m).live_nonempty
  have hm : n < m := (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  let z' := Tail.approximation a n m z
  have hO' : z' ∈ O := by
    apply hsub
    intro i hi
    have hsup : i.val ≤ F.sup Subtype.val := Finset.le_sup hi
    have him : i.val < m := (Nat.lt_succ_of_le hsup).trans_le (le_max_right _ _)

    have he : z' i = a i.val := by simp only [z',Tail.approximation,dite_eq_left him]
    exact he.symm ▸ (hV i hi).2
  have htail : Tail.approximation a (n+1) m z ∈ (D.tests (n+1)).live :=
    D.approx_in_live a ha (Nat.succ_le_of_lt hm) hz
  refine ⟨z',hO',⟨(a n,Tail.approximation a (n+1) m z),⟨ha n,htail⟩,?_⟩⟩
  exact Tail.approximation_step a hm z

theorem transfer_back (D : ChainData X) (a : ∀ i, X i) (ha : ∀ i, a i ∈ (D.boxes i).val)
    (m n : ℕ) (h : Tail.fromArray n a ∈ (D.tests n).test m) :
    Tail.fromArray 0 a ∈ D.start.test m := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    rw [← Tail.fromArray_step a n]
    exact (D.step n).inherited m (a n) (Tail.fromArray (n+1) a) (ha n) h

theorem solve (D : ChainData X) : ∃ K : (i : ℕ) → Candidate (X i),
    (∀ i, D.good i (K i)) ∧
    ∀ a : (i : ℕ) → X i, (∀ i, a i ∈ (K i).val) → ∀ m, Tail.fromArray 0 a ∈ D.start.test m :=
  ⟨D.boxes,(fun i => (D.step i).good),fun a ha m => D.transfer_back a ha m m (D.own_test a ha m)⟩

end ChainData

noncomputable def ProductCandidate {X : ℕ → Type} [∀ i, TopologicalSpace (X i)]
    (K : (i : ℕ) → Candidate (X i)) : Candidate ((i : ℕ) → X i) :=
  ⟨univ.pi (fun i => (K i).val), isCompact_univ_pi (fun i => (K i).property.1),
    ⟨(fun i => (K i).property.2.some),fun i _ => (K i).property.2.some_mem⟩⟩

noncomputable def collectInside {X : Type*} [TopologicalSpace X] {V : Set X} (K : Candidate X)
    (hKV : K.val ⊆ V) : Candidate V := by
  let S : Set V := Subtype.val ⁻¹' K.val
  have hIm : Subtype.val '' S = K.val := by
    ext x
    exact ⟨fun ⟨y,hy,he⟩ => he ▸ hy,fun hx => ⟨⟨x,hKV hx⟩,hx,rfl⟩⟩
  have hK : IsCompact S := (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ V)).isCompact_iff.mpr
    (hIm.symm ▸ K.property.1)
  let x := K.property.2.some
  have hx : x ∈ K.val := K.property.2.some_mem
  exact ⟨S,hK,⟨⟨x,hKV hx⟩,hx⟩⟩

theorem collectInside_val_image {X : Type*} [TopologicalSpace X] {V : Set X} (K : Candidate X)
    (hKV : K.val ⊆ V) : (ambientCandidate (collectInside K hKV)).val = K.val := by
  ext x
  exact ⟨fun ⟨y,hy,he⟩ => he ▸ hy,fun hx => ⟨⟨x,hKV hx⟩,hx,rfl⟩⟩

def ProfiledProduct {X : ℕ → Type} [∀ i, TopologicalSpace (X i)]
    (P : (i : ℕ) → Candidate (X i) → Prop) {V : Set ((i : ℕ) → X i)}
    (K : Candidate V) : Prop :=
  ∃ L : (i : ℕ) → Candidate (X i), (∀ i, P i (L i)) ∧
    (ambientCandidate K).val = (ProductCandidate L).val

theorem local_fusion_of_any_profiles {X : ℕ → Type} [∀ i, TopologicalSpace (X i)]
    [∀ i, PolishSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (P : (i : ℕ) → Candidate (X i) → Prop) (hP : ∀ i, LocallyCofinal (P i))
    {V : Set ((i : ℕ) → X i)} (hV : IsOpen V) (hVn : V.Nonempty)
    {D : Set V} (hD : D ∈ residual V) :
    ∃ K : Candidate V, ProfiledProduct P K ∧ K.val ⊆ D := by
  classical
  let _ : PolishSpace ((i : ℕ) → X i) := PolishSpace.mk
  let _ : PolishSpace V := hV.polishSpace
  obtain ⟨D₀,hSub,hG,hde⟩ := (mem_residual (X := V)).mp hD
  obtain ⟨H,hHo,hH⟩ := hG.eq_iInter_nat
  have hHd (n : ℕ) : Dense (H n) := hde.mono (by rw [hH]; exact iInter_subset _ _)
  have hext (n : ℕ) : ∃ U : Set ((i : ℕ) → X i), IsOpen U ∧ Subtype.val ⁻¹' U = H n :=
    isOpen_induced_iff.mp (hHo n)
  let e := Tail.all (X := X)
  let Z := e '' V
  let Tst (n : ℕ) := e '' (V ∩ (hext n).choose)
  have hZo : IsOpen Z := e.isOpenMap _ hV
  have hTsto (n : ℕ) : IsOpen (Tst n) := e.isOpenMap _ (hV.inter (hext n).choose_spec.1)
  let f (q : V) : Z := ⟨e q.val,mem_image_of_mem _ q.property⟩
  have hf : Continuous f := (e.continuous.comp continuous_subtype_val).subtype_mk _
  have hfs : Surjective f := by
    rintro ⟨z,⟨q,hq,rfl⟩⟩
    exact ⟨⟨q,hq⟩,rfl⟩
  have hTstd (n : ℕ) : Dense (Subtype.val ⁻¹' Tst n : Set Z) := by
    have hpull : f ⁻¹' (Subtype.val ⁻¹' Tst n : Set Z) = H n := by
      ext q
      rw [← (hext n).choose_spec.2]
      constructor
      · rintro ⟨z,hz,he⟩
        have heq : z = q.val := e.injective he
        change q.val ∈ (hext n).choose
        rw [← heq]
        exact hz.2
      · intro hq
        exact ⟨q.val,⟨q.property,hq⟩,rfl⟩
    refine dense_iff_inter_open.mpr fun O hO hOne => ?_
    obtain ⟨x,hx⟩ := hOne
    obtain ⟨q,rfl⟩ := hfs x
    obtain ⟨a,ha,haO⟩ := (hHd n).exists_mem_open (hO.preimage hf)
      (⟨q,hx⟩ : (f ⁻¹' O).Nonempty)
    have h : a ∈ f ⁻¹' (Subtype.val ⁻¹' Tst n : Set Z) := by rwa [hpull]
    exact ⟨f a,haO,h⟩
  let tests : TailTests X 0 := ⟨Z,hZo,hVn.image _,Tst,hTsto,hTstd⟩
  let data : ChainData X := ⟨P,hP,tests⟩
  obtain ⟨K,hProfiles,hAll⟩ := data.solve
  have hKV : (ProductCandidate K).val ⊆ V := by
    intro a ha
    obtain ⟨u,hu,he⟩ := hAll a (fun i => ha i (mem_univ i)) 0
    have hu' : u = a := e.injective he
    exact hu' ▸ hu.1
  refine ⟨collectInside (ProductCandidate K) hKV,
    ⟨K,hProfiles,collectInside_val_image _ _⟩,?_⟩
  intro a ha
  change a.val ∈ (ProductCandidate K).val at ha
  apply hSub
  rw [hH]
  apply mem_iInter.mpr
  intro n
  obtain ⟨u,hu,he⟩ := hAll a.val (fun i => ha i (mem_univ i)) n
  have hu' : u = a.val := e.injective he
  have hh : a ∈ Subtype.val ⁻¹' (hext n).choose := by
    change a.val ∈ (hext n).choose
    rw [← hu']
    exact hu.2
  rwa [(hext n).choose_spec.2] at hh

/-- Product rectangle at the level of per-factor compact predicates;
in particular simultaneous row/head comparisons can be retained. -/
theorem compactproduct_profiles {X : ℕ → Type} [∀ i, TopologicalSpace (X i)]
    [∀ i, PolishSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (P : (i : ℕ) → Candidate (X i) → Prop) (hP : ∀ i, LocallyCofinal (P i))
    {V : Set ((i : ℕ) → X i)} (hV : IsOpen V) (hVn : V.Nonempty)
    {W : Type} [TopologicalSpace W] [PolishSpace W] [Nonempty W]
    {D : Set (W×V)} (hD : D ∈ residual (W×V)) :
    ∃ K : Candidate V, ProfiledProduct P K ∧ (∀ᵇ w : W, ∀ v ∈ K.val, (w,v) ∈ D) := by
  let _ : PolishSpace ((i : ℕ) → X i) := PolishSpace.mk
  let _ : PolishSpace V := hV.polishSpace
  exact comeagre_sections_choose_compact hD (ProfiledProduct P) (fun _ _ hB =>
    local_fusion_of_any_profiles P hP hV hVn hB)

def AmbientCopy {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (F : Setoid Y) (K : Candidate Y) : Prop :=
  ∃ f : Y → K.val, Measurable f ∧ ∀ a b, F a b ↔ F (f a).val (f b).val

/-- Borel-test form of the printed compact rectangle hypothesis. -/
def BorelCompactRectangle {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    (F : Setoid Y) : Prop :=
  ∀ V : Set Y, IsOpen V → V.Nonempty →
    ∀ (W : Type) [TopologicalSpace W] [PolishSpace W] [Nonempty W]
      [MeasurableSpace W] [BorelSpace W],
    ∀ D : Set (W × V), MeasurableSet D → D ∈ residual (W × V) →
      ∃ K : Candidate V, Carries F K ∧ (∀ᵇ w : W, ∀ v ∈ K.val, (w,v) ∈ D)

theorem localAmbient_of_rectangle {Y : Type} [TopologicalSpace Y]
    [MeasurableSpace Y] {F : Setoid Y} (hF : BorelCompactRectangle F) :
    LocallyCofinal (AmbientCopy F) := by
  intro V hV hVn D hD hDr
  let W := Unit
  let _ : TopologicalSpace W := ⊥
  let _ : PolishSpace W := (PolishSpace.mk : PolishSpace Unit)
  let _ : MeasurableSpace W := borel W
  let _ : BorelSpace W := ⟨rfl⟩
  let Q : Set (W×V) := Prod.snd ⁻¹' D
  have hQ : MeasurableSet Q := hD.preimage measurable_snd
  have hQR : Q ∈ residual (W×V) :=
    tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd hDr
  obtain ⟨K,⟨f,hf,hfR⟩,hSec⟩ := hF V hV hVn W Q hQ hQR
  obtain ⟨w,hw,_⟩ := (dense_of_mem_residual hSec).exists_mem_open isOpen_univ
    (univ_nonempty : (univ : Set W).Nonempty)
  let g (y : Y) : (ambientCandidate K).val := ⟨(f y).val.val,⟨(f y).val,(f y).property,rfl⟩⟩
  have hg : Measurable g :=
    (measurable_subtype_coe.comp (measurable_subtype_coe.comp hf)).subtype_mk
  exact ⟨K,⟨g,hg,hfR⟩,fun z hz => hw z hz⟩

def productSetoid {X : ℕ → Type} (F : (i : ℕ) → Setoid (X i)) : Setoid ((i : ℕ) → X i) where
  r x y := ∀ i, F i (x i) (y i)
  iseqv := ⟨fun _ i => (F i).iseqv.refl _,fun h i => (F i).iseqv.symm (h i),
    fun h h' i => (F i).iseqv.trans (h i) (h' i)⟩

theorem profiledProduct_carries {X : ℕ → Type} [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] (F : (i : ℕ) → Setoid (X i)) {V : Set ((i : ℕ) → X i)}
    {K : Candidate V} (hK : ProfiledProduct (fun i => AmbientCopy (F i)) K) :
    Carries (productSetoid F) K := by
  classical
  obtain ⟨L,hL,hset⟩ := hK
  choose f hfb hfr using hL
  let fRaw (a : (i : ℕ) → X i) (i : ℕ) := (f i (a i)).val
  have hfB : Measurable fRaw := measurable_pi_iff.mpr fun i =>
    (measurable_subtype_coe.comp (hfb i)).comp (measurable_pi_apply i)
  have hfK (a : (i : ℕ) → X i) : fRaw a ∈ (ambientCandidate K).val := by
    rw [hset]
    exact fun i _ => (f i (a i)).property
  have hfV (a : (i : ℕ) → X i) : fRaw a ∈ V := by
    obtain ⟨u,_,he⟩ := hfK a
    exact he ▸ u.property
  let fV (a : (i : ℕ) → X i) : V := ⟨fRaw a,hfV a⟩
  have hfVK (a : (i : ℕ) → X i) : fV a ∈ K.val := by
    obtain ⟨u,hu,he⟩ := hfK a
    have heq : u = fV a := Subtype.ext he
    exact heq ▸ hu
  let g (a : (i : ℕ) → X i) : K.val := ⟨fV a,hfVK a⟩
  refine ⟨g,hfB.subtype_mk.subtype_mk,fun a b => ?_⟩
  exact forall_congr' fun i => hfr i (a i) (b i)

/-- Printed `tf:compactproduct`: countable products of arbitrary
compact-rectangle factors; the rectangular carrier is literally a
product of full-degree compact sets, not just an abstract carrier. -/
theorem compactproduct {X : ℕ → Type} [∀ i, TopologicalSpace (X i)]
    [∀ i, PolishSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (F : (i : ℕ) → Setoid (X i)) (hF : ∀ i, BorelCompactRectangle (F i))
    {V : Set ((i : ℕ) → X i)} (hV : IsOpen V) (hVn : V.Nonempty)
    {W : Type} [TopologicalSpace W] [PolishSpace W] [Nonempty W]
    {D : Set (W×V)} (hD : D ∈ residual (W×V)) :
    ∃ K : Candidate V, Carries (productSetoid F) K ∧
      ProfiledProduct (fun i => AmbientCopy (F i)) K ∧ (∀ᵇ w : W, ∀ v ∈ K.val, (w,v) ∈ D) := by
  obtain ⟨K,hK,hGood⟩ := compactproduct_profiles (fun i => AmbientCopy (F i))
    (fun i => localAmbient_of_rectangle (hF i)) hV hVn hD
  exact ⟨K,profiledProduct_carries F hK,hK,hGood⟩

end InvariantsUniversality.CompactProduct

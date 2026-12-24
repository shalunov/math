import IUPrimeChainValidRelationCodes493

open Set Function MeasureTheory MeasurableSpace Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.PrimeChain
open PrimeExtension

abbrev PrimeSourceTape := ℕ×(Cantor×Cantor)

def guardedCodeRelation {b : Ordinal.{0}} (L : BorelEquivalenceCodeLayer b)
    (a : CountableRank) (p q : Cantor×Cantor) : Prop :=
  p.1=q.1 ∧ if p.1∈validCodeLayer L a then relationAt L.code p.1 p.2 q.2 else p.2=q.2

theorem guardedCodeRelation_valid {b : Ordinal.{0}} (L : BorelEquivalenceCodeLayer b)
    (a : CountableRank) : Equivalence (guardedCodeRelation L a) := by
  constructor
  · rintro ⟨c,x⟩
    refine ⟨rfl,?_⟩
    by_cases h : c∈validCodeLayer L a
    · simpa only [ite_eq_left h] using (validCodeLayer_valid L h).refl x
    · simp [h]
  · rintro ⟨c,x⟩ ⟨d,y⟩ ⟨e,h⟩
    change c=d at e
    subst d
    refine ⟨rfl,?_⟩
    by_cases hc : c∈validCodeLayer L a
    · simp only [ite_eq_left hc] at h ⊢
      exact (validCodeLayer_valid L hc).symm h
    · simp only [ite_eq_right hc] at h ⊢
      exact h.symm
  · rintro ⟨c,x⟩ ⟨d,y⟩ ⟨e,z⟩ ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
    change c=d at h₁
    change d=e at h₃
    subst d
    subst e
    refine ⟨rfl,?_⟩
    by_cases hc : c∈validCodeLayer L a
    · simp only [ite_eq_left hc] at h₂ h₄ ⊢
      exact (validCodeLayer_valid L hc).trans h₂ h₄
    · simp only [ite_eq_right hc] at h₂ h₄ ⊢
      exact h₂.trans h₄

theorem guardedCodeRelation_borel {b : Ordinal.{0}} (L : BorelEquivalenceCodeLayer b)
    (a : CountableRank) : MeasurableSet {p : (Cantor×Cantor)×(Cantor×Cantor) |
      guardedCodeRelation L a p.1 p.2} := by
  let Z := (Cantor×Cantor)×(Cantor×Cantor)
  let c : Z→Cantor := fun p=>p.1.1
  let d : Z→Cantor := fun p=>p.2.1
  let x : Z→Cantor := fun p=>p.1.2
  let y : Z→Cantor := fun p=>p.2.2
  have mc : Measurable c := measurable_fst.comp measurable_fst
  have md : Measurable d := measurable_fst.comp measurable_snd
  have mx : Measurable x := measurable_snd.comp measurable_fst
  have my : Measurable y := measurable_snd.comp measurable_snd
  let P := c ⁻¹' validCodeLayer L a
  let Q := {p : Z | relationAt L.code (c p) (x p) (y p)}
  have mP : MeasurableSet P := (validCodeLayer_borel L a).preimage mc
  have mQ : MeasurableSet Q := relationAt_borel L.universal.1.measurableSet mc mx my
  have m : MeasurableSet ({p : Z | c p=d p} ∩ ((P∩Q)∪(Pᶜ∩{p : Z | x p=y p}))) :=
    (measurableSet_eq_fun mc md).inter ((mP.inter mQ).union (mP.compl.inter (measurableSet_eq_fun mx my)))
  convert m using 1
  ext p
  change (c p=d p ∧ (if p∈P then p∈Q else x p=y p)) ↔ _
  simp only [mem_inter_iff,mem_union,mem_compl_iff]
  change (c p=d p ∧ (if p∈P then p∈Q else x p=y p)) ↔
    (c p=d p ∧ (p∈P ∧ p∈Q ∨ p∉P ∧ x p=y p))
  by_cases h : p∈P <;> simp [h]

@[simp] theorem guardedCodeRelation_on_valid {b : Ordinal.{0}} (L : BorelEquivalenceCodeLayer b)
    {a : CountableRank} {c : Cantor} (h : c∈validCodeLayer L a) (x y : Cantor) :
    guardedCodeRelation L a (c,x) (c,y) ↔ relationAt L.code c x y := by
  simp [guardedCodeRelation,h]

def countableSumRel {X : Type*} (R : ℕ→X→X→Prop) (p q : ℕ×X) : Prop :=
  p.1=q.1 ∧ R p.1 p.2 q.2

theorem countableSumRel_equiv {X : Type*} {R : ℕ→X→X→Prop}
    (h : ∀ n,Equivalence (R n)) : Equivalence (countableSumRel R) := by
  refine ⟨fun p=>⟨rfl,(h _).refl _⟩,?_,?_⟩
  · rintro ⟨n,x⟩ ⟨m,y⟩ ⟨e,k⟩
    change n=m at e
    subst m
    exact ⟨rfl,(h n).symm k⟩
  · rintro ⟨n,x⟩ ⟨m,y⟩ ⟨r,z⟩ ⟨e,k⟩ ⟨t,l⟩
    change n=m at e
    change m=r at t
    subst m
    subst r
    exact ⟨rfl,(h n).trans k l⟩

theorem countableSumRel_borel {X : Type*} [MeasurableSpace X]
    {R : ℕ→X→X→Prop} (h : ∀ n,MeasurableSet {p : X×X | R n p.1 p.2}) :
    MeasurableSet {p : (ℕ×X)×(ℕ×X) | countableSumRel R p.1 p.2} := by
  let Z := (ℕ×X)×(ℕ×X)
  let f : Z→ℕ := fun p=>p.1.1
  let g : Z→ℕ := fun p=>p.2.1
  let b : Z→X×X := fun p=>(p.1.2,p.2.2)
  have mf : Measurable f := measurable_fst.comp measurable_fst
  have mg : Measurable g := measurable_fst.comp measurable_snd
  have mb : Measurable b := (measurable_snd.comp measurable_fst).prodMk
    (measurable_snd.comp measurable_snd)
  let T (n : ℕ) := f ⁻¹' {n} ∩ g ⁻¹' {n} ∩ b ⁻¹' {p : X×X | R n p.1 p.2}
  have mT (n : ℕ) : MeasurableSet (T n) :=
    (((measurableSet_singleton n).preimage mf).inter
      ((measurableSet_singleton n).preimage mg)).inter ((h n).preimage mb)
  convert MeasurableSet.iUnion mT using 1
  ext p
  rcases p with ⟨⟨n,x⟩,⟨m,y⟩⟩
  simp only [countableSumRel,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,
    mem_singleton_iff,T,f,g,b]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨n,⟨rfl,rfl⟩,h⟩
  · rintro ⟨i,⟨rfl,rfl⟩,h⟩
    exact ⟨rfl,h⟩

abbrev PrimeEquivalenceCodeBank := ∀ b : CountableRank,BorelEquivalenceCodeLayer (max 1 b.val)

theorem exists_primeEquivalenceCodeBank : Nonempty PrimeEquivalenceCodeBank := by
  have h (b : CountableRank) : max 1 b.val < ω₁ :=
    max_lt (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one) b.property
  exact ⟨fun b=>(exists_borelEquivalenceCodeLayer ⟨max 1 b.val,h b⟩ (le_max_left _ _)).some⟩

theorem stageAllCountableRanks (a : CountableRank) :
    ∃ f : ℕ→Iic a.val,Surjective f := by
  let : Nonempty (Iic a.val) := ⟨⟨0,show (0 : Ordinal.{0})≤a.val from zero_le⟩⟩
  let e : Iic a.val → Iio (Order.succ a.val) :=
    fun b=>⟨b.val,(show b.val≤a.val from b.property).trans_lt (Order.lt_succ _)⟩
  let : Countable (Iio (Order.succ a.val)) :=
    (Cardinal.countable_Iio_of_lt_omega_one ((Cardinal.isSuccLimit_omega 1).succ_lt a.property)).to_subtype
  let : Countable (Iic a.val) := (show Injective e from
    fun _ _ h => Subtype.ext (congrArg (fun b : Iio (Order.succ a.val)=>b.val) h)).countable
  exact exists_surjective_nat _

noncomputable def sourceCodeEnumerate (a : CountableRank) : ℕ→CountableRank :=
  fun n=>⟨((stageAllCountableRanks a).choose n).val,
    (show ((stageAllCountableRanks a).choose n).val≤a.val from
      ((stageAllCountableRanks a).choose n).property).trans_lt a.property⟩

theorem sourceCodeEnumerate_surj {a b : CountableRank} (h : b≤a) :
    ∃ n,sourceCodeEnumerate a n=b := by
  obtain ⟨n,hn⟩ := (stageAllCountableRanks a).choose_spec ⟨b.val,h⟩
  exact ⟨n,Subtype.ext (congrArg (fun b : Iic a.val=>b.val) hn)⟩

noncomputable def boundedSourceCodeRelation (L : PrimeEquivalenceCodeBank) (a : CountableRank) :
    PrimeSourceTape→PrimeSourceTape→Prop :=
  countableSumRel (fun n=>guardedCodeRelation (L (sourceCodeEnumerate a n)) a)

theorem boundedSourceCodeRelation_borel (L : PrimeEquivalenceCodeBank) (a : CountableRank) :
    MeasurableSet {p : PrimeSourceTape×PrimeSourceTape | boundedSourceCodeRelation L a p.1 p.2} :=
  countableSumRel_borel (fun n=>guardedCodeRelation_borel (L (sourceCodeEnumerate a n)) a)

theorem boundedSourceCodeRelation_equiv (L : PrimeEquivalenceCodeBank) (a : CountableRank) :
    Equivalence (boundedSourceCodeRelation L a) :=
  countableSumRel_equiv (fun n=>guardedCodeRelation_valid (L (sourceCodeEnumerate a n)) a)

universe u

theorem boundedSourceCodeRelation_cofinal (L : PrimeEquivalenceCodeBank)
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (E : X→X→Prop) (mE : MeasurableSet {p : X×X | E p.1 p.2}) (hE : Equivalence E) :
    ∃ a : CountableRank, ∃ f : X→PrimeSourceTape,Measurable f ∧
      ∀ x y,boundedSourceCodeRelation L a (f x) (f y) ↔ E x y := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  obtain ⟨e,me,he⟩ := measurable_injection_nat_bool_of_countablySeparated X
  let F := extendedRelation e E
  have mF := extendedRelation_measurable (me.measurableEmbedding he) mE
  have hF : Equivalence F :=
    ⟨extendedRelation_refl e E hE.refl,
     fun h=>extendedRelation_symm e E (fun _ _=>hE.symm) _ _ h,
     fun h k=>extendedRelation_trans he E (fun _ _ _=>hE.trans) _ _ _ h k⟩
  obtain ⟨b,hb₁,hb₂,hb⟩ := PrimeSigma.allBorel mF
  let β : CountableRank := ⟨b,hb₂⟩
  obtain ⟨c,d,hc,hR⟩ := fixed_rank_equivalence_gets_code (L β)
    (hb.mono (le_max_right 1 b)) hF
  let a : CountableRank := ⟨max b d.val,max_lt hb₂ d.property⟩
  obtain ⟨n,hn⟩ := sourceCodeEnumerate_surj (a:=a) (b:=β) (le_max_left _ _)
  let f : X→PrimeSourceTape := fun x=>(n,c,e x)
  refine ⟨a,f,measurable_const.prodMk (measurable_const.prodMk me),?_⟩
  intro x y
  change (n=n ∧ guardedCodeRelation (L (sourceCodeEnumerate a n)) a (c,e x) (c,e y)) ↔ _
  rw [hn]
  have hca : c∈validCodeLayer (L β) a :=
    (L β).witness.pruned_mono (show d.val≤max b d.val from le_max_right _ _) hc
  simp only [true_and,guardedCodeRelation_on_valid _ hca]
  exact (hR _ _).trans (extendedRelation_read he E _ _)

end InvariantsUniversality.PrimeChain

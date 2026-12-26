import IUFixedTables

/-!
# Events at the supplied generic filter

For negation it suffices to meet a single ground decision set for the
index in question. For a bounded existential, the extra coordinate
ranges over the child names of the bound and keeps the original tag.
-/

set_option autoImplicit false
noncomputable section
namespace IU1082.Conventional.Tables
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

variable {M D : Z} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ tableSentences, s.Realize M []) (hD : D ∈ M)
    {G : Set P.Conditions} (hG : Generic P G) {f g : Z → Z} {u v : Z → Prop}

abbrev Occurs (P : InternalForcing M) (G : Set P.Conditions) (D : Z) (u : Z → Prop) :=
  Event M D P.carrier P.orderCode G u

theorem changeEvent (H : Occurs P G D u) (e : ∀ i ∈ D, u i ↔ v i) : Occurs P G D v := by
  obtain ⟨F,hF,H⟩ := H
  exact ⟨F,hF,fun i hi => ⟨(H i hi).1,(e i hi).symm.trans (H i hi).2⟩⟩

include P hM h

theorem inter {F T : Z} (hF : F ∈ M) (hT : T ∈ M) : F ∩ T ∈ M := by
  have S : ∀ a ∈ M, ∀ b ∈ M, ∃ U ∈ M, ∀ e ∈ M, e ∈ U ↔ e ∈ a ∧ e ∈ b :=
    ev P hM h .meet
  obtain ⟨U,hU,s⟩ := S F hF T hT
  suffices U = F ∩ T by rwa [← this]
  apply ZFSet.ext
  intro z
  rw [mem_inter]
  exact ⟨fun hz => (s _ (P.down hU hz)).mp hz,fun hz => (s _ (P.down hF hz.1)).mpr hz⟩

include hG
theorem conj (hu : Occurs P G D u) (hv : Occurs P G D v) :
    Occurs P G D (fun i => u i ∧ v i) := by
  obtain ⟨F,hF,eF⟩ := hu
  obtain ⟨T,hT,eT⟩ := hv
  refine ⟨_,inter P hM h hF hT,fun i hi => ⟨?_,?_⟩⟩
  · intro p q hx hq
    exact mem_inter.mpr ⟨(eF i hi).1 p q (mem_inter.mp hx).1 hq,
      (eT i hi).1 p q (mem_inter.mp hx).2 hq⟩
  · simp only [(eF i hi).2,(eT i hi).2]
    constructor
    · rintro ⟨⟨p,hp,hf⟩,q,hq,ht⟩
      obtain ⟨r,hr,hrp,hrq⟩ := hG.directed hp hq
      exact ⟨r,hr,mem_inter.mpr ⟨(eF i hi).1 p r hf hrp,(eT i hi).1 q r ht hrq⟩⟩
    · rintro ⟨r,hr,he⟩
      exact ⟨⟨r,hr,(mem_inter.mp he).1⟩,r,hr,(mem_inter.mp he).2⟩

include hD

def Avoid (C O F i p : Z) : Prop := ∀ q ∈ C, pair q p ∈ O → pair i q ∉ F

theorem neg (hu : Occurs P G D u) : Occurs P G D (fun i => ¬u i) := by
  obtain ⟨F,hF,eF⟩ := hu
  have S : ∀ c ∈ M, ∀ o ∈ M, ∀ d ∈ M, ∀ f' ∈ M, ∀ s ∈ M, ∃ T ∈ M,
      ∀ e ∈ M, e ∈ T ↔ e ∈ s ∧ ∃ i ∈ d, ∃ p ∈ c, e = pair i p ∧ Avoid c o f' i p :=
    ev P hM h .complement
  have R : ∀ c ∈ M, ∀ o ∈ M, ∀ t ∈ M, ∀ i ∈ M, ∃ Y ∈ M, ∀ p ∈ M,
      p ∈ Y ↔ p ∈ c ∧ (pair i p ∈ t ∨ Avoid c o t i p) := ev P hM h .decideEvent
  have hb := (hM.checkFragment P).prod hD P.carrier_mem
  obtain ⟨T,hT,s⟩ := S _ P.carrier_mem _ P.order_mem _ hD F hF _ hb
  refine ⟨T,hT,fun i hi => ?_⟩
  have spec (p : P.Conditions) : pair i p.val ∈ T ↔ Avoid P.carrier P.orderCode F i p.val := by
    have hm := pair_mem_prod.mpr ⟨hi,p.property⟩
    rw [s _ (P.down hb hm)]
    constructor
    · rintro ⟨_,j,_,r,_,he,ha⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp he
      exact ha
    · exact fun ha => ⟨hm,i,hi,_,p.property,rfl,ha⟩
  constructor
  · intro p q hh hq
    exact (spec q).mpr fun r hr hrq => (spec p).mp hh _ hr (P.trans (p := ⟨r,hr⟩) hrq hq)
  simp only [(eF i hi).2]
  constructor
  · intro hn
    obtain ⟨Y,hY,sY⟩ := R _ P.carrier_mem _ P.order_mem _ hF _ (P.down hD hi)
    obtain ⟨p,hp,hpY⟩ := hG.meets hY (fun {t} ht => ((sY _ (P.down hY ht)).mp ht).1) (by
      intro p
      by_cases he : ∃ q : P.Conditions, P.le q p ∧ pair i q.val ∈ F
      · obtain ⟨q,hq,hf⟩ := he
        exact ⟨q,hq,(sY _ (P.down P.carrier_mem q.property)).mpr ⟨q.property,.inl hf⟩⟩
      · exact ⟨p,P.refl p,(sY _ (P.down P.carrier_mem p.property)).mpr
          ⟨p.property,.inr fun q hq hqp hf => he ⟨⟨q,hq⟩,hqp,hf⟩⟩⟩)
    exact ⟨p,hp,(spec p).mpr (((sY _ (P.down hY hpY)).mp hpY).2.resolve_left
      (fun hf => hn ⟨p,hp,hf⟩))⟩
  · rintro ⟨p,hp,ht⟩ ⟨q,hq,hf⟩
    obtain ⟨r,_,hrp,hrq⟩ := hG.directed hp hq
    exact (spec p).mp ht _ r.property hrp ((eF i hi).1 q r hf hrq)

def AtomSep (M : Z) (R : Z → Z → Z → Z → Z → Z → Prop) : Prop :=
  ∀ c ∈ M, ∀ o ∈ M, ∀ d ∈ M, ∀ f' ∈ M, ∀ g' ∈ M, ∀ s ∈ M, ∃ T ∈ M,
    ∀ e ∈ M, e ∈ T ↔ e ∈ s ∧ ∃ i ∈ d, ∃ p ∈ c, e = pair i p ∧
      ∃ x ∈ M, ∃ y ∈ M, pair i x ∈ f' ∧ pair i y ∈ g' ∧ R M c o p x y

omit h hG in
private theorem atomic (R : Z → Z → Z → Z → Z → Z → Prop)
    (S : AtomSep M R) (W : P.Conditions → Z → Z → Prop)
    (spec : ∀ p : P.Conditions, ∀ x ∈ M, ∀ y ∈ M, R M P.carrier P.orderCode p.val x y ↔ W p x y)
    (mono : ∀ p q x y, P.le q p → W p x y → W q x y)
    (hf : Column M D f) (hg : Column M D g) :
    Occurs P G D (fun i => ∃ p ∈ G, W p (f i) (g i)) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨T,hT,eT⟩ := hg
  have B := hM.checkFragment P
  have hb := B.prod hD P.carrier_mem
  obtain ⟨Y,hY,s⟩ := S _ P.carrier_mem _ P.order_mem _ hD F hF T hT _ hb
  refine ⟨Y,hY,fun i hi => ?_⟩
  have e (p : P.Conditions) : pair i p.val ∈ Y ↔ W p (f i) (g i) := by
    have hm := pair_mem_prod.mpr ⟨hi,p.property⟩
    rw [s _ (P.down hb hm)]
    constructor
    · rintro ⟨_,j,_,r,_,he,x,hx,y,hy,hf,hg,hR⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp he
      rw [← (eF _ hi _).mp hf, ← (eT _ hi _).mp hg]
      exact (spec p _ hx _ hy).mp hR
    · intro hw
      have hf := (eF i hi _).mpr rfl
      have hg := (eT i hi _).mpr rfl
      have hx := P.down (B.sUnion (B.sUnion hF)) (rhs hf)
      have hy := P.down (B.sUnion (B.sUnion hT)) (rhs hg)
      exact ⟨hm,i,hi,_,p.property,rfl,_,hx,_,hy,hf,hg,(spec p _ hx _ hy).mpr hw⟩
  exact ⟨fun p q hp hq => (e q).mpr (mono p q _ _ hq ((e p).mp hp)),
    exists_congr fun p => and_congr_right fun _ => (e p).symm⟩

omit h hG hD in
theorem column_mem (hf : Column M D f) {i} (hi : i ∈ D) : f i ∈ M := by
  obtain ⟨F,hF,eF⟩ := hf
  have B := hM.checkFragment P
  exact P.down (B.sUnion (B.sUnion hF)) (rhs ((eF i hi _).mpr rfl))

theorem equal (hf : Column M D f) (hg : Column M D g) :
    Occurs P G D (fun i => val P G (f i) = val P G (g i)) := by
  refine changeEvent P (atomic P hM hD EqFormula.Forced (ev P hM h .equality)
    (AtomicForcesEq P) (fun p _ hx _ hy => internalEq_iff P (hM.eqFragment P) p hx hy)
    (fun _ _ _ _ => atomicForcesEq_mono) hf hg) ?_
  exact fun i hi => (ground_atomic_eq P hM hG (column_mem P hM hf hi)
    (column_mem P hM hg hi)).symm

theorem member (hf : Column M D f) (hg : Column M D g) :
    Occurs P G D (fun i => val P G (f i) ∈ val P G (g i)) := by
  refine changeEvent P (atomic P hM hD DecisionFormula.Member (ev P hM h .inclusion)
    (AtomicForcesMem P) (fun p _ hx _ hy => DecisionFormula.member_iff P (hM.eqFragment P) p hx hy)
    (fun _ _ _ _ => atomicForcesMem_mono) hf hg) ?_
  exact fun i hi => (ground_atomic_mem P hM hG (column_mem P hM hf hi)
    (column_mem P hM hg hi)).symm

theorem project (hf : Column M D f) (Q : Z → Z → Prop)
    (ht : ∀ U ∈ M, Occurs P G (prod D U) (fun z => Q (fst z) (val P G (snd z)))) :
    Occurs P G D (fun i => ∃ x ∈ val P G (f i), Q i x) := by
  obtain ⟨F,hF,eF⟩ := hf
  have B := hM.checkFragment P
  let U := fiber (sUnion (fiber F))
  have hU : U ∈ M := B.sUnion (B.sUnion (B.sUnion (B.sUnion (B.sUnion hF))))
  obtain ⟨T,hT,eT⟩ := ht U hU
  have S : ∀ c ∈ M, ∀ o ∈ M, ∀ d ∈ M, ∀ u' ∈ M, ∀ f' ∈ M, ∀ t ∈ M, ∀ s ∈ M,
      ∃ L ∈ M, ∀ e ∈ M, e ∈ L ↔ e ∈ s ∧ ∃ i ∈ d, ∃ q ∈ c, e = pair i q ∧
        ∃ a ∈ M, ∃ j ∈ u', ∃ r ∈ c, pair i a ∈ f' ∧ pair j r ∈ a ∧
          pair q r ∈ o ∧ pair (pair i j) q ∈ t := ev P hM h .project
  have hb := B.prod hD P.carrier_mem
  obtain ⟨L,hL,eL⟩ := S _ P.carrier_mem _ P.order_mem _ hD _ hU _ hF _ hT _ hb
  refine ⟨L,hL,fun i hi => ?_⟩
  have hfi := (eF i hi _).mpr rfl
  have spec (q : P.Conditions) : pair i q.val ∈ L ↔
      ∃ j ∈ U, ∃ r : P.Conditions, pair j r.val ∈ f i ∧ P.le q r ∧ pair (pair i j) q.val ∈ T := by
    have hm := pair_mem_prod.mpr ⟨hi,q.property⟩
    rw [eL _ (P.down hb hm)]
    constructor
    · rintro ⟨_,i',_,q',_,he,a,_,j,hj,r,hr,ha,hjr,hq,hτ⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp he
      rw [(eF _ hi _).mp ha] at hjr
      exact ⟨j,hj,⟨r,hr⟩,hjr,hq,hτ⟩
    · rintro ⟨j,hj,r,hjr,hq,hτ⟩
      exact ⟨hm,i,hi,_,q.property,rfl,_,P.down (B.sUnion (B.sUnion hF)) (rhs hfi),
        j,hj,_,r.property,hfi,hjr,hq,hτ⟩
  have tj (j : Z) (hj : j ∈ U) := eT _ (pair_mem_prod.mpr ⟨hi,hj⟩)
  simp only [fst_pair,snd_pair] at tj
  constructor
  · intro p q hp hq
    obtain ⟨j,hj,r,hjr,hp',ht'⟩ := (spec p).mp hp
    exact (spec q).mpr ⟨j,hj,r,hjr,P.trans hq hp',(tj _ hj).1 p q ht' hq⟩
  constructor
  · rintro ⟨x,hx,H⟩
    obtain ⟨j,r,hjr,hr,rfl⟩ := (mem_val P G _ _).mp hx
    have hj : j ∈ U := child_bound (mem_sUnion.mpr ⟨_,rhs hfi,hjr⟩)
    obtain ⟨p,hp,ht'⟩ := (tj j hj).2.mp H
    obtain ⟨q,hq,hqp,hqr⟩ := hG.directed hp hr
    exact ⟨q,hq,(spec q).mpr ⟨j,hj,r,hjr,hqr,(tj j hj).1 p q ht' hqp⟩⟩
  · rintro ⟨q,hq,hqL⟩
    obtain ⟨j,hj,r,hjr,hqr,ht'⟩ := (spec q).mp hqL
    exact ⟨_,(mem_val P G _ _).mpr ⟨j,r,hjr,hG.upward hq hqr,rfl⟩,(tj j hj).2.mpr ⟨q,hq,ht'⟩⟩

end IU1082.Conventional.Tables

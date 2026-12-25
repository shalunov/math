import IUTagged
import IUPrintLevel

/-! §3.7.2, converse. Printed height is n + 2. This file is independent of §3.6.1. -/
open Set Function Filter Topology
namespace InvariantsUniversality.ShaniFilter

variable {n : ℕ}

theorem empty_iff (w : Tagged (n+1)) : w = .inl () ↔ meaning w = ∅ := by
  cases w with
  | inl u => simp [meaning]
  | inr p => simp [meaning]

theorem taggedRel_iff (u v : Tagged (n+1)) : taggedRel u v ↔ meaning u = meaning v := by
  cases u <;> cases v <;> simp [taggedRel,meaning,shRel,Rel,entries]
  exact fun h => Set.range_nonempty _ |>.ne_empty h.symm

theorem taggedEquivalence (n : ℕ) : Equivalence (@taggedRel n) := by
  cases n with
  | zero =>
    constructor
    · rintro (_|_) <;> trivial
    · rintro (_|_) (_|_) h <;> exact h
    · rintro (_|_) (_|_) (_|_) h g <;> simp_all [taggedRel,shRel,Rel]
  | succ n =>
    exact ⟨fun _ => (taggedRel_iff _ _).mpr rfl, fun h =>
      (taggedRel_iff _ _).mpr ((taggedRel_iff _ _).mp h).symm, fun h g =>
      (taggedRel_iff _ _).mpr (((taggedRel_iff _ _).mp h).trans ((taggedRel_iff _ _).mp g))⟩

/-- No injectivity or genericity restriction on the input. -/
def L (x : X (n+1)) : Set (Value n) := ⋂ J : Rows, ⋃₀ B (d x) (lastM x) J

lemma L_mono {x y : X (n+1)}
    (h : ∀ J, ∃ K, B (d x) (lastM x) K ⊆ B (d y) (lastM y) J) : L x ⊆ L y := by
  intro z hz
  apply mem_iInter.mpr
  intro J
  obtain ⟨K,hK⟩ := h J
  exact sUnion_mono hK (mem_iInter.mp hz K)

theorem L_invariant {x y : X (n+1)} (h : E x y) : L x = L y := by
  obtain ⟨f,g⟩ := compare_iff.mp h
  exact Subset.antisymm (L_mono f) (L_mono g)

def kept (x : X (n+1)) (j : ℕ) :=
  ∀ J : Rows, ∃ i, Live (lastM x) J i ∧ x.val.2.1 i j = true

theorem kept_borel (j : ℕ) : Measurable (fun x : X (n+1) => kept x j) := by
  have m : Measurable (fun x : X (n+1) => x.val.2) := measurable_subtype_coe.snd
  exact .forall fun J => .exists fun i => (live_borel m.snd J i).and
    (m.fst.eval.eval.eq_const true)

/-- Raw incidence tests detect membership of the actual value even with repetitions. -/
theorem kept_iff (x : X (n+1)) (j : ℕ) :
    kept x j ↔ entries (prev (forget x)) j ∈ L x := by
  have hc : Consistent (d x) (lastM x) := consistent x.property.1 x.property.2
  have ha : Consistent (entries (prev (forget x))) x.val.2.1 :=
    consistent x.property.1.1 x.property.1.2
  constructor
  · intro h
    apply mem_iInter.mpr
    intro J
    obtain ⟨i,hi,hj⟩ := h J
    exact ⟨d x i,(survives hc i).mpr hi,(selected ha j i).mpr hj⟩
  · intro h J
    obtain ⟨_,hb,hj⟩ := mem_iInter.mp h J
    obtain ⟨i,rfl⟩ := hb.1
    exact ⟨i,(survives hc i).mp hb,(selected ha j i).mp hj⟩

theorem L_image (x : X (n+1)) :
    L x = entries (prev (forget x)) '' {j | kept x j} := by
  ext z
  constructor
  · intro h
    obtain ⟨_,hb,hj⟩ := mem_iInter.mp h ∅
    obtain ⟨i,rfl⟩ := hb.1
    change z ∈ S (entries (prev (forget x))) x.val.2.1 i at hj
    obtain ⟨j,_,rfl⟩ := hj
    exact ⟨j,(kept_iff x j).mpr h,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact (kept_iff x j).mp hj

def accessible (j : ℕ) (J : Rows) :=
  {z : Mat × Mat | ∃ i, Live z.2 J i ∧ z.1 i j = true}

lemma accessible_open (j : ℕ) (J : Rows) : IsOpen (accessible j J) := by
  unfold accessible Live
  rw [ofPred_exists]
  apply isOpen_iUnion
  intro i
  rw [ofPred_and]
  refine IsOpen.inter ?_ ((isOpen_discrete ({true} : Set Bool)).preimage
    (show Continuous (fun z : Mat × Mat => z.1 i j) by fun_prop))
  simp_rw [ofPred_forall]
  apply isOpen_biInter_finset
  intro k _
  exact (isOpen_discrete ({false} : Set Bool)).preimage
    (show Continuous (fun z : Mat × Mat => z.2 k i) by fun_prop)

lemma accessible_dense (j : ℕ) (J : Rows) : Dense (accessible j J) := by
  rintro ⟨a,M⟩
  let b (k : ℕ) : Mat := fun i l => if i = k then true else a i l
  let N (k : ℕ) : Mat := fun l i => if i = k then false else M l i
  have hb : Tendsto b atTop (𝓝 a) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l => tendsto_const_nhds.congr' ?_
    exact (eventually_gt_atTop i).mono fun _ hi => (ite_eq_right hi.ne).symm
  have hN : Tendsto N atTop (𝓝 M) := by
    refine tendsto_pi_nhds.mpr fun l => tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
    exact (eventually_gt_atTop i).mono fun _ hi => (ite_eq_right hi.ne).symm
  apply mem_closure_of_tendsto (hb.prodMk_nhds hN)
  exact Eventually.of_forall fun k => ⟨k,by simp [Live,N],by simp [b]⟩

theorem all_kept (n : ℕ) : ∀ᵇ x : X (n+1), ∀ j, kept x j := by
  have hg : ∀ᵇ z : Mat × Mat, ∀ j J, z ∈ accessible j J :=
    eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun J =>
      residual_of_dense_open (accessible_open j J) (accessible_dense j J)
  have hd : DenseRange (Subtype.val : X (n+1) → Raw (n+1)) :=
    (dense_of_mem_residual generic_X).mono fun z hz => ⟨⟨z,hz⟩,rfl⟩
  exact (downGeneric IsInducing.subtypeVal hd).eventually
    ((tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd).eventually hg)

/-- The auxiliary code is used only in the nonempty case. -/
lemma printKept (n : ℕ) :
    ∃ f : X (n+1) → Level (n+1), Measurable f ∧
      ∀ x, (∃ j, kept x j) → range (entries (f x)) = L x := by
  classical
  let W (x : X (n+1)) (j : ℕ) := kept x j ∨ ¬∃ k, kept x k
  have mw (j) : Measurable (fun x => W x j) :=
    (kept_borel j).or (Measurable.exists kept_borel).not
  have nw (x) : ∃ j, W x j := by
    by_cases h : ∃ j, kept x j
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,.inl hj⟩
    · exact ⟨0,.inr h⟩
  obtain ⟨r,hr,hgood,hfix⟩ := enumerateKept mw nw
  let p (x : X (n+1)) : P n := fun i => x.val.1 i.castSucc
  let a (x : X (n+1)) := x.val.1 (Fin.last n)
  have hp : Measurable p := .of_eval fun _ => measurable_subtype_coe.fst.eval
  have ha : Measurable a := measurable_subtype_coe.fst.eval
  obtain ⟨q,b,hq,hb,vq,eq⟩ := printRows hp ha (fun x => x.property.1.1) hr
  let f (x : X (n+1)) : Level (n+1) :=
    ⟨Fin.snoc (α := fun _ => Mat) (q x) (b x),
      by simpa only [OK,Fin.snoc_castSucc,Fin.snoc_last] using vq x⟩
  refine ⟨f,Measurable.subtype_mk (snocMeas hq hb),?_⟩
  intro x he
  have val (i) : entries (f x) i = entries (prev (forget x)) (r x i) := by
    simp only [entries,f,Fin.snoc_castSucc,Fin.snoc_last]
    exact eq x i
  rw [L_image]
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨r x i,(hgood x i).resolve_right (not_not.mpr he),(val i).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,by rw [val,hfix x i (.inl hi)]⟩

def recoveryDomain (n : ℕ) : Set (X (n+1)) := {x | ∀ j, kept x j}

/-- A single Borel comeager domain gives both equality of sets and literal code recovery. -/
theorem recoveryOnDomain (n : ℕ) :
    MeasurableSet (recoveryDomain n) ∧ recoveryDomain n ∈ residual (X (n+1)) ∧
    ∃ f : X (n+1) → Tagged (n+1), HomB E taggedRel f ∧
      (∀ x, meaning (f x) = L x) ∧ (∀ x, f x = .inl () ↔ L x = ∅) ∧
      ∀ x ∈ recoveryDomain n, L x = range (entries (prev (forget x))) ∧
        f x = .inr (prev (forget x)) := by
  refine ⟨(Measurable.forall kept_borel).setOf,all_kept n,?_⟩
  classical
  obtain ⟨g,hg,hv⟩ := printKept n
  let f (x : X (n+1)) : Tagged (n+1) :=
    if ∀ j, kept x j then .inr (prev (forget x))
    else if ∃ j, kept x j then .inr (g x) else .inl ()
  have hf : Measurable f := Measurable.ite (Measurable.forall kept_borel).setOf
    (measurable_inr.comp (Measurable.subtype_mk measurable_subtype_coe.fst))
    (Measurable.ite (Measurable.exists kept_borel).setOf
      (measurable_inr.comp hg) measurable_const)
  have value (x) : meaning (f x) = L x := by
    unfold f
    split
    · rename_i h
      rw [L_image]
      simp [meaning,h]
    · split
      · exact hv x (by assumption)
      · rename_i h
        rw [L_image]
        push Not at h
        simp [meaning,h]
  refine ⟨f,⟨hf,fun x y h => (taggedRel_iff _ _).mpr ?_⟩,value,
    fun x => by rw [empty_iff,value],?_⟩
  · exact (value x).trans ((L_invariant h).trans (value y).symm)
  · intro x hx
    have e : f x = .inr (prev (forget x)) := ite_eq_left hx
    exact ⟨(value x).symm.trans (congrArg meaning e),e⟩

theorem recoveryPositive (n : ℕ) :
    ∃ f : X (n+1) → Tagged (n+1), HomB E taggedRel f ∧
      (∀ x, meaning (f x) = L x) ∧ (∀ x, f x = .inl () ↔ L x = ∅) ∧
      ∀ᵇ x, f x = .inr (prev (forget x)) := by
  obtain ⟨_,_,f,hf,hv,he,h⟩ := recoveryOnDomain n
  exact ⟨f,hf,hv,he,(all_kept n).mono fun x hx => (h x hx).2⟩

theorem recoveryTwo :
    ∃ p : Level 0, HomB (@E 0) shRel (fun _ => p) ∧ ∀ x : X 0, p = prev (forget x) :=
  ⟨⟨fun i => Fin.elim0 i,trivial⟩,⟨measurable_const, fun _ _ _ => trivial⟩,
    fun _ => Subsingleton.elim _ _⟩

theorem recovery (n : ℕ) :
    ∃ f : X n → Tagged n, HomB E taggedRel f ∧ ∀ᵇ x, f x = .inr (prev (forget x)) := by
  cases n with
  | zero =>
    obtain ⟨p,_,hp⟩ := recoveryTwo
    exact ⟨fun _ => .inr p,⟨measurable_const,fun _ _ _ => trivial⟩,
      Eventually.of_forall fun x => congrArg Sum.inr (hp x)⟩
  | succ n =>
    obtain ⟨f,h,_,_,g⟩ := recoveryPositive n
    exact ⟨f,h,g⟩

end InvariantsUniversality.ShaniFilter

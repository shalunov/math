import MixedProduct
import MixedNames

/-!
# Interpreting the power calculation on arbitrary actual names

A local roster of Boolean rows gives a total set-name enumeration of the
internal power set. A separated family excludes even a partially defined
smaller enumeration on any positive event, by turning that same event into
a collapse of the checked cardinal.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
universe u

namespace MixedNames
open Set Order Cardinal Ordinal EastonBV EastonBV.Name EastonBV.SetFormula EastonGround

section Power
variable {B : Type u} [CompleteBooleanAlgebra B]

/-- The subset of the checked ordinal with the given Boolean coefficients. -/
def subsetName (a : Ordinal.{u}) (f : a.ToType → B) : Name B :=
  .sup a.ToType (fun i => check (ordLabel a i)) f

theorem subsetName_read (a : Ordinal.{u}) (f : a.ToType → B) (x : a.ToType) :
    mem (check (ordLabel a x)) (subsetName a f) = f x :=
  ground_indicator_read (ordLabel a) (ordLabel_inj a) f x

theorem subsetName_normalize (a : Ordinal.{u}) (U : Name B) :
    sub U (check (ordPreset a)) ≤
      beq U (subsetName a (fun i => mem (check (ordLabel a i)) U)) := by
  have h := normalize_check_subset (ordPreset a) (Γ := sub U (check (ordPreset a)))
    (x := U) le_rfl
  rw [check_ordPreset] at h ⊢
  exact h

/-- All Boolean subsets. This is an actual name, indexed by a set in the
ground universe, with membership tested on arbitrary names. -/
def powerName (a : Ordinal.{u}) : Name B :=
  namedFamilyValues (B := B) (subsetName a)

theorem powerName_mem (a : Ordinal.{u}) (U : Name B) :
    mem U (powerName a) = sub U (check (ordPreset a)) := by
  change (⨆ f : a.ToType → B, ⊤ ⊓ beq U (subsetName a f)) = _
  simp only [top_inf_eq]
  refine le_antisymm (iSup_le fun f => ?_)
    (le_iSup_of_le _ (subsetName_normalize a U))
  rw [beq_iff]
  refine inf_le_left.trans ?_
  apply le_iInf
  intro i
  apply le_himp_iff.2
  refine (sub_apply (le_refl (sub U (subsetName a f))) i).trans ?_
  change (⨆ j : a.ToType, f j ⊓ beq (U.item i) (check (ordLabel a j))) ≤ _
  rw [checkedRoster_mem]
  exact iSup_mono fun _ => inf_le_right

theorem subsetName_mem_power (a : Ordinal.{u}) (f : a.ToType → B) :
    mem (subsetName a f) (powerName a) = ⊤ := by
  change (⨆ g : a.ToType → B, ⊤ ⊓ beq (subsetName a f) (subsetName a g)) = ⊤
  exact top_unique (le_iSup_of_le f (by rw [beq_refl,top_inf_eq]))

/-- The Boolean value that a smaller ordinal admits a partial enumeration
covering the entire set-name A. -/
def smallerRosterTruth (A : Name B) (c : Cardinal.{u}) : B :=
  allNameSome (check (ordPreset c.ord))
    (fun J => ⨆ G : Name B, bankFunctionTruth A J G ⊓ bankCoverageTruth A J G)

/-- A total functional enumeration at c, and no smaller partial enumeration. -/
def powerExactTruth (a : Ordinal.{u}) (c : Cardinal.{u}) : B :=
  let A : Name B := powerName a
  let I : Name B := check (ordPreset c.ord)
  (⨆ G : Name B, bankFunctionTruth A I G ⊓ bankCoverageTruth A I G ⊓
    totalGraphTruth A I G) ⊓ (smallerRosterTruth A c)ᶜ

private def weightedGraph {V : Type u} (d : Ordinal.{u}) (Z : V → Name B)
    (W : d.ToType → V → B) : Name B :=
  .sup (d.ToType × V) (fun p => pair (check (ordLabel d p.1)) (Z p.2))
    (fun p => W p.1 p.2)

private theorem weightedGraph_read {V : Type u} (d : Ordinal.{u}) (Z : V → Name B)
    (W : d.ToType → V → B) (i : d.ToType) (v : Name B) :
    mem (pair (check (ordLabel d i)) v) (weightedGraph d Z W) =
    ⨆ j, W i j ⊓ beq v (Z j) := by
  classical
  change (⨆ p : d.ToType × V, W p.1 p.2 ⊓
    beq (pair (check (ordLabel d i)) v) (pair (check (ordLabel d p.1)) (Z p.2))) = _
  simp only [canonicalPair_beq_eq]
  apply le_antisymm
  · apply iSup_le
    rintro ⟨k,j⟩
    by_cases h : i = k
    · subst k
      exact le_iSup_of_le j (by rw [beq_refl,top_inf_eq])
    · rw [check_beq,ite_eq_right (fun he => h (ordLabel_inj d _ _ he)),bot_inf_eq,inf_bot_eq]
      exact bot_le
  · exact iSup_le fun j => le_iSup_of_le (i,j) (by rw [beq_refl,top_inf_eq])

private theorem weightedGraph_functional {V : Type u} (A : Name B)
    (d : Ordinal.{u}) (Z : V → Name B) (W : d.ToType → V → B)
    (h : ∀ i j k, W i j ⊓ W i k ≤ beq (Z j) (Z k)) :
    bankFunctionTruth A (check (ordPreset d)) (weightedGraph d Z W) = ⊤ := by
  let G := weightedGraph d Z W
  apply top_unique
  apply le_iInf
  intro i
  apply le_himp_iff.2
  rw [top_inf_eq,checkedRoster_mem]
  apply iSup_le
  intro t
  apply le_iInf
  intro v
  apply le_himp_iff.2
  apply le_iInf
  intro w
  apply le_himp_iff.2
  apply le_himp_iff.2
  have hread (v : Name B) : beq i (check (ordLabel d t)) ⊓ mem (pair i v) G ≤
      ⨆ j, W t j ⊓ beq v (Z j) :=
    (predicate_graph G v i _).trans_eq (weightedGraph_read d Z W t v)
  refine (le_inf
    ((le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
      (inf_le_right.trans inf_le_left)).trans (hread v))
    ((le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
      (inf_le_right.trans inf_le_right)).trans (hread w))).trans ?_
  rw [iSup_inf_eq]
  apply iSup_le
  intro j
  rw [inf_iSup_eq]
  apply iSup_le
  intro k
  have hjk : (W t j ⊓ beq v (Z j)) ⊓ (W t k ⊓ beq w (Z k)) ≤ beq (Z j) (Z k) :=
    (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans (h t j k)
  exact (le_inf ((le_inf (inf_le_left.trans inf_le_right) hjk).trans (beq_trans _ _ _))
    (inf_le_right.trans (inf_le_right.trans_eq (beq_symm _ _)))).trans (beq_trans _ _ _)

private theorem weightedGraph_coverage {V : Type u} (A : Name B)
    (d : Ordinal.{u}) (Z : V → Name B) (W : d.ToType → V → B) (C : B)
    (h : ∀ v : Name B, C ⊓ mem v A ≤ ⨆ i, ⨆ j, W i j ⊓ beq v (Z j)) :
    C ≤ bankCoverageTruth A (check (ordPreset d)) (weightedGraph d Z W) := by
  apply le_iInf
  intro v
  apply le_himp_iff.2
  refine (h v).trans ?_
  apply iSup_le
  intro i
  apply le_iSup_of_le (check (ordLabel d i))
  rw [checkedRoster_mem_at,top_inf_eq,weightedGraph_read]

private theorem graphInFiber_disjoint {A J G : Name B} {C : B} (hf : C ≤ bankFunctionTruth A J G)
    (i v w : Name B) (hi : mem i J = ⊤) (hv : mem v A = ⊤) (hw : mem w A = ⊤)
    (he : beq v w = ⊥) : C ⊓ mem (pair i v) G ⊓ (C ⊓ mem (pair i w) G) ≤ ⊥ := by
  have hi' := hf.trans (iInf_le _ i)
  rw [hi,top_himp] at hi'
  have hv' := hi'.trans (iInf_le _ v)
  rw [hv,top_himp] at hv'
  have hw' := hv'.trans (iInf_le _ w)
  rw [hw,top_himp,he] at hw'
  exact (le_inf (inf_le_left.trans inf_le_left)
    (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))).trans
      (le_himp_iff.mp hw')

/-- Transfer a possible small enumeration of A to a small enumeration of c,
retaining its Boolean event. W is obtained directly from the alleged graph. -/
theorem smallerRoster_le_collapse {A : Name B} {c : Cardinal.{u}}
    (E : c.ord.ToType → Name B) (hE : ∀ i, mem (E i) A = ⊤)
    (hsep : ∀ i j, i ≠ j → beq (E i) (E j) = ⊥) :
    smallerRosterTruth A c ≤ cardinalCollapseTruth c := by
  classical
  let R (J : Name B) := ⨆ G : Name B, bankFunctionTruth A J G ⊓ bankCoverageTruth A J G
  have hR : ∀ x y : Name B, beq x y ⊓ R x ≤ R y := by
    intro x y
    unfold R
    rw [inf_iSup_eq]
    exact iSup_mono fun G => predicate_inf (functionalGraph_domain_congr A G)
      (coversGraph_domain_congr A G) x y
  change allNameSome (check (ordPreset c.ord)) R ≤ _
  rw [allNameSome_checkOrdinal _ R hR]
  apply iSup_le
  intro z
  let d := z.toOrd.val
  let J : Name B := check (ordPreset d)
  let K : Name B := check (ordPreset c.ord)
  apply iSup_le
  intro G
  let C := bankFunctionTruth A J G ⊓ bankCoverageTruth A J G
  let Z (i : c.ord.ToType) : Name B := check (ordLabel c.ord i)
  let W (j : d.ToType) (i : c.ord.ToType) := C ⊓ mem (pair (check (ordLabel d j)) (E i)) G
  have hfun : ∀ j i k, W j i ⊓ W j k ≤ beq (Z i) (Z k) := by
    intro j i k
    rcases eq_or_ne i k with rfl | hik
    · rw [beq_refl]
      exact le_top
    · have hf : C ≤ bankFunctionTruth A J G := inf_le_left
      exact (graphInFiber_disjoint hf _ _ _ (checkedRoster_mem_at d j) (hE i)
        (hE k) (hsep i k hik)).trans bot_le
  have hcov (i : c.ord.ToType) : C ≤ ⨆ j, W j i := by
    have h : C ≤ bankCoverageTruth A J G := inf_le_right
    have hi := h.trans (iInf_le _ (E i))
    rw [hE i,top_himp] at hi
    change C ≤ allNameSome (check (ordPreset d)) (fun j => mem (pair j (E i)) G) at hi
    rw [allNameSome_checkOrdinal d _ (predicate_graph G (E i))] at hi
    unfold W
    rw [← inf_iSup_eq]
    exact le_inf le_rfl hi
  apply le_iSup_of_le J
  refine le_inf ?_ (le_iSup_of_le (weightedGraph d Z W) (le_inf ?_ ?_))
  · change C ≤ mem (check (ordPreset d)) (check (ordPreset c.ord))
    rw [check_mem_exact,ite_eq_left (ordPreset_mem_of_lt z.toOrd.property)]
    exact le_top
  · rw [weightedGraph_functional K d Z W hfun]
    exact le_top
  · apply weightedGraph_coverage K d Z W C
    intro v
    unfold K
    rw [checkedRoster_mem,inf_iSup_eq]
    apply iSup_le
    intro i
    refine (inf_le_inf_right _ (hcov i)).trans ?_
    rw [iSup_inf_eq]
    exact iSup_mono fun j => le_iSup_of_le i le_rfl

end Power

section Interpretation

variable {P : Type u} [Preorder P] {a : Ordinal.{u}} {c : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B

/-- Local version of Cover, to test small rosters even under a condition. -/
def CoversBelow (p : P) (X : Type u) (c : Cardinal.{u}) : Prop :=
  ∃ K : Type u, #K ≤ c ∧ ∃ E : K → X → B,
    ∀ (G : X → B) (q : P), q ≤ p → ∃ r ≤ q, ∃ k, ∀ x, ∀ t ≤ r,
      (condition t ≤ G x ↔ condition t ≤ E k x)

theorem Cover.below {X : Type u} (h : Cover P X c) (p : P) : CoversBelow p X c := by
  obtain ⟨K,hK,E,hE⟩ := h
  exact ⟨K,hK,E,fun G q _ => hE G q⟩

private theorem local_implication (p : P) (U V : B)
    (h : ∀ t ≤ p, condition t ≤ U → condition t ≤ V) :
    condition p ⊓ U ≤ V := by
  intro r hr
  obtain ⟨hp,hU⟩ := (roSet_inf _ _ _).mp hr
  apply (regularize_roSet V r).mp
  intro t ht
  obtain ⟨x,hx,hxp⟩ := (lower_mem_double (principalDown P p) r).mp hp t ht
  exact ⟨x,hx,(condition_le_iff _ _).mp (h x hxp
    ((condition_le_iff _ _).mpr ((U : LowerSet P).lower (hx.trans ht) hU)))⟩

theorem subsetName_forced_eq (p : P) (f g : a.ToType → B)
    (h : ∀ x, ∀ t ≤ p, condition t ≤ f x ↔ condition t ≤ g x) :
    condition p ≤ beq (subsetName a f) (subsetName a g) := by
  rw [beq_iff]
  apply le_inf
  · apply le_iInf
    intro i
    apply le_himp_iff.mpr
    exact (local_implication p (f i) (g i) fun t ht => (h i t ht).mp).trans_eq
      (subsetName_read a g i).symm
  · apply le_iInf
    intro i
    apply le_himp_iff.mpr
    exact (local_implication p (g i) (f i) fun t ht => (h i t ht).mpr).trans_eq
      (subsetName_read a f i).symm

theorem subsetName_agree {p : P} {f g : a.ToType → B}
    (h : condition p ≤ beq (subsetName a f) (subsetName a g)) (x : a.ToType) :
    condition p ≤ f x ↔ condition p ≤ g x := by
  rw [beq_iff] at h
  constructor
  · intro hx
    exact ((le_inf le_rfl hx).trans (sub_apply (h.trans inf_le_left) x)).trans_eq
      (subsetName_read a g x)
  · intro hx
    exact ((le_inf le_rfl hx).trans (sub_apply (h.trans inf_le_right) x)).trans_eq
      (subsetName_read a f x)

/-- Every subset-name, including a name defined only locally as a subset,
is equal on its event to one of the checked ordinal's indexed entries. -/
private theorem roster_from_rows (C : B)
    (h : ∃ K : Type u, #K ≤ c ∧ ∃ E : K → a.ToType → B,
      ∀ (G : a.ToType → B) (p : P), condition p ≤ C →
        ∃ q ≤ p, ∃ k, ∀ x, ∀ t ≤ q, condition t ≤ G x ↔ condition t ≤ E k x) :
    ∃ Z : c.ord.ToType → N, (∀ i, mem (Z i) (powerName a) = ⊤) ∧
      ∀ U : N, C ⊓ sub U (check (ordPreset a)) ≤ ⨆ i, beq U (Z i) := by
  classical
  obtain ⟨K,hK,E,hE⟩ := h
  obtain ⟨e⟩ := (Cardinal.le_def K c.ord.ToType).mp
    (hK.trans_eq (mk_ord_toType c).symm)
  let F := Function.extend e E (fun _ _ => ⊥)
  let Z (i : c.ord.ToType) := subsetName a (F i)
  refine ⟨Z,fun i => subsetName_mem_power a (F i),?_⟩
  intro U
  let G (x : a.ToType) := mem (check (ordLabel a x)) U
  intro r hr
  obtain ⟨hrC,hrU⟩ := (roSet_inf _ _ _).mp hr
  apply (roSet_iSup _ _).mpr
  intro p hp
  have hpC := (condition_le_iff p C).mpr ((C : LowerSet P).lower hp hrC)
  obtain ⟨q,hq,k,hk⟩ := hE G p hpC
  refine ⟨q,hq,e k,(condition_le_iff _ _).mp ?_⟩
  have hU : condition q ≤ beq U (subsetName a G) :=
    (condition_mono (hq.trans hp)).trans
      (((condition_le_iff _ _).mpr hrU).trans (subsetName_normalize a U))
  have hZ : Z (e k) = subsetName a (E k) := by
    unfold Z F
    rw [e.injective.extend_apply]
  rw [hZ]
  exact (le_inf hU (subsetName_forced_eq q G (E k) hk)).trans (beq_trans _ _ _)

theorem Cover.actual_roster (h : Cover P a.ToType c) :
    ∃ Z : c.ord.ToType → N, (∀ i, mem (Z i) (powerName a) = ⊤) ∧
      ∀ U : N, sub U (check (ordPreset a)) ≤ ⨆ i, beq U (Z i) := by
  obtain ⟨K,hK,E,hE⟩ := h
  simpa only [top_inf_eq] using roster_from_rows (a := a) (c := c) (⊤ : B)
    ⟨K,hK,E,fun G p _ => hE G p⟩

theorem CoversBelow.actual_roster {p : P} (h : CoversBelow p a.ToType c) :
    ∃ Z : c.ord.ToType → N, (∀ i, mem (Z i) (powerName a) = ⊤) ∧
      ∀ U : N, condition p ⊓ sub U (check (ordPreset a)) ≤ ⨆ i, beq U (Z i) := by
  obtain ⟨K,hK,E,hE⟩ := h
  apply roster_from_rows
  refine ⟨K,hK,E,?_⟩
  intro G r hr
  obtain ⟨q,hq,hqp⟩ := (lower_mem_double (principalDown P p) r).mp
    ((condition_le_iff _ _).mp hr) r le_rfl
  obtain ⟨s,hs,h⟩ := hE G q hqp
  exact ⟨s,hs.trans hq,h⟩

private theorem enumerate_roster (C : B) (Z : c.ord.ToType → N)
    (hZ : ∀ i, mem (Z i) (powerName a) = ⊤)
    (h : ∀ U : N, C ⊓ sub U (check (ordPreset a)) ≤ ⨆ i, beq U (Z i)) :
    let A : N := powerName a
    let I : N := check (ordPreset c.ord)
    ∃ G : N, bankFunctionTruth A I G = ⊤ ∧ C ≤ bankCoverageTruth A I G ∧
      totalGraphTruth A I G = ⊤ := by
  classical
  intro A I
  let W (i j : c.ord.ToType) : B := if i = j then ⊤ else ⊥
  let G := weightedGraph c.ord Z W
  refine ⟨G,weightedGraph_functional A c.ord Z W ?_,
    weightedGraph_coverage A c.ord Z W C ?_,?_⟩
  · intro i j k
    by_cases hij : i = j
    · subst j
      by_cases hik : i = k
      · subst k
        rw [beq_refl]
        exact le_top
      · rw [show W i k = ⊥ from ite_eq_right hik,inf_bot_eq]
        exact bot_le
    · rw [show W i j = ⊥ from ite_eq_right hij,bot_inf_eq]
      exact bot_le
  · intro U
    unfold A
    rw [powerName_mem]
    refine (h U).trans (iSup_mono fun i => le_iSup_of_le i ?_)
    rw [show W i i = ⊤ from ite_eq_left rfl,top_inf_eq]
  · apply top_unique
    apply le_iInf
    intro x
    apply le_himp_iff.mpr
    unfold I
    rw [top_inf_eq,checkedRoster_mem]
    apply iSup_le
    intro i
    apply le_iSup_of_le (Z i)
    rw [hZ i,top_inf_eq]
    have hpair : mem (pair (check (ordLabel c.ord i)) (Z i)) G = ⊤ := by
      unfold G
      rw [weightedGraph_read]
      exact top_unique (le_iSup_of_le i (by rw [beq_refl,inf_top_eq]; exact (ite_eq_left rfl).ge))
    have ht := predicate_graph G (Z i) (check (ordLabel c.ord i)) x
    rwa [hpair,inf_top_eq,beq_symm] at ht

theorem Cover.actual_enumeration (h : Cover P a.ToType c) :
    let A : N := powerName a
    let I : N := check (ordPreset c.ord)
    ∃ G : N, bankFunctionTruth A I G = ⊤ ∧ bankCoverageTruth A I G = ⊤ ∧
      totalGraphTruth A I G = ⊤ := by
  obtain ⟨Z,hZ,hcov⟩ := h.actual_roster
  obtain ⟨G,hf,hc,ht⟩ := enumerate_roster (⊤ : B) Z hZ
    (fun U => (top_inf_eq _).le.trans (hcov U))
  exact ⟨G,hf,top_unique hc,ht⟩

theorem Separated.actual_family (h : Separated P a.ToType c) :
    ∃ E : c.ord.ToType → N, (∀ i, mem (E i) (powerName a) = ⊤) ∧
      ∀ i j, i ≠ j → beq (E i) (E j) = ⊥ := by
  obtain ⟨E,hE⟩ := h
  refine ⟨fun i => subsetName a (E i),fun i => subsetName_mem_power a (E i),?_⟩
  intro i j hij
  apply bot_unique
  intro p hp
  obtain ⟨q,hq,x,hx⟩ := hE i j hij p
  exact (hx (subsetName_agree ((condition_mono hq).trans
    ((condition_le_iff p _).mpr hp)) x)).elim

theorem Separated.no_smaller_actual_roster (h : Separated P a.ToType c)
    (hp : (cardinalCollapseTruth c : B) = ⊥) :
    (smallerRosterTruth (powerName a) c : B) = ⊥ := by
  obtain ⟨E,hE,hsep⟩ := h.actual_family
  exact bot_unique ((smallerRoster_le_collapse E hE hsep).trans_eq hp)

theorem Separated.no_smaller_local_cover (h : Separated P a.ToType c)
    (hp : (cardinalCollapseTruth c : B) = ⊥) {e : Cardinal.{u}} (he : e < c) (p : P) :
    ¬ CoversBelow p a.ToType e := by
  classical
  intro hc
  obtain ⟨Z,hZ,hcov⟩ := hc.actual_roster
  obtain ⟨G,hf,hg,_⟩ := enumerate_roster (condition p) Z hZ hcov
  have hsm : condition p ≤ smallerRosterTruth (powerName a) c := by
    apply le_iSup_of_le (check (ordPreset e.ord))
    refine le_inf ?_ (le_iSup_of_le G (le_inf (le_top.trans_eq hf.symm) hg))
    rw [check_mem_exact,ite_eq_left (ordPreset_mem_of_lt (ord_lt_ord.mpr he))]
    exact le_top
  exact roSet_bot p ((condition_le_iff p _).mp (hsm.trans_eq (h.no_smaller_actual_roster hp)))

theorem powerExactTruth_eq_top (hc : Cover P a.ToType c) (hs : Separated P a.ToType c)
    (hp : (cardinalCollapseTruth c : B) = ⊥) : (powerExactTruth a c : B) = ⊤ := by
  obtain ⟨G,hf,hg,ht⟩ := hc.actual_enumeration
  dsimp only [powerExactTruth]
  rw [hs.no_smaller_actual_roster hp,compl_bot,inf_top_eq]
  exact top_unique (le_iSup_of_le G (by rw [hf,hg,ht,inf_top_eq,inf_top_eq]))

end Interpretation
end MixedNames
end

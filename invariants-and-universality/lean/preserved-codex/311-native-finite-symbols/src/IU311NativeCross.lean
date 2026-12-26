import IU311NativeList
import IUBorelCategoryStock

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open InvariantsUniversality.Chapter4.CategoryNames
open InvariantsUniversality.Chapter4.Interval1873Gregory
open InvariantsUniversality.BorelCategory
open IU311FiniteSymbols IU311Omit IU311NativeList
open scoped Classical IU311FiniteSymbols Topology

namespace IU311NativeCross

def optPayload : Option Cantor → Cantor :=
  Sum.elim id (fun _ => fun _ => false) ∘ (Equiv.optionEquivSumPUnit.{0} Cantor)

theorem optPayload_measurable : Measurable optPayload := by
  apply (measurable_id.sumElim measurable_const).comp
  rw [measurable_iff_comap_le]
  exact le_rfl

theorem optPayload_some (w : Cantor) : optPayload (some w) = w := rfl

theorem opt_some_payload {o : Option Cantor} (h : o ≠ none) : o = some (optPayload o) := by
  cases o
  · exact (h rfl).elim
  · rfl

section

variable {D P Q : Type*}
  [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [PolishSpace D]
  [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [PolishSpace P]
  [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] [PolishSpace Q]

/-- Project a marked list through the category quantifier, without yet using
the separate zero–one law for the original tail. -/
def largeList (L : D × P → Padded) (d : D) : Set Cantor :=
  {w | ∃ᵇ p : P, w ∈ denote (L (d,p))}

omit [PolishSpace D] in
theorem largeList_measurable (L : D × P → Padded) (hL : Measurable L) :
    MeasurableSet {dw : D × Cantor | dw.2 ∈ largeList L dw.1} := by
  let a (x : (D × Cantor) × P) : (D × P) × Cantor := ((x.1.1,x.2),x.1.2)
  have ma : Measurable a := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
    (measurable_snd.comp measurable_fst)
  let S : Set ((D × Cantor) × P) := a ⁻¹' {x : (D × P) × Cantor | x.2 ∈ denote (L x.1)}
  have e : {dw : D × Cantor | dw.2 ∈ largeList L dw.1} = largeParameters S univ := by
    ext dw
    change (∃ᵇ p : P, dw.2 ∈ denote (L (dw.1,p))) ↔
      ¬IsMeagre (Section S dw ∩ univ)
    rw [inter_univ]
    rfl
  rw [e]
  exact measurableSet_largeParameters ((memberBorel L hL).preimage ma) isOpen_univ

def CrossRight (L : D × P → Padded) (R : D × Q → Padded) (z : (D × P) × Q) : Prop :=
  ∀ w ∈ denote (L z.1), w ∈ denote (R (z.1.1,z.2)) → w ∈ largeList R z.1.1

omit [PolishSpace D] [TopologicalSpace P] [BorelSpace P] [PolishSpace P] in
theorem crossRight_borel {L : D × P → Padded} {R : D × Q → Padded}
    (hL : Measurable L) (hR : Measurable R) : MeasurableSet {z | CrossRight L R z} := by
  let Out (i : ℕ) (z : (D × P) × Q) := L z.1 i
  let w (i : ℕ) (z : (D × P) × Q) := optPayload (Out i z)
  have mo (i : ℕ) : Measurable (Out i) := (hL.comp measurable_fst).eval
  have mw (i : ℕ) : Measurable (w i) := optPayload_measurable.comp (mo i)
  have md : Measurable (fun z : (D × P) × Q => z.1.1) := measurable_fst.comp measurable_fst
  have mq : Measurable (fun z : (D × P) × Q => (z.1.1,z.2)) := md.prodMk measurable_snd
  have E : {z | CrossRight L R z} =
      ⋂ i : ℕ, {z | Out i z ≠ none → w i z ∈ denote (R (z.1.1,z.2)) → w i z ∈ largeList R z.1.1} := by
    ext z
    simp only [CrossRight, mem_ofPred_eq,mem_iInter]
    constructor
    · intro h i hn hp
      exact h (w i z) ⟨i,opt_some_payload hn⟩ hp
    · rintro h w' ⟨i,hi⟩ hp
      have e : w i z = w' := by change optPayload (Out i z) = w'; rw [show Out i z = some w' from hi]; rfl
      exact e ▸ h i (by rw [show Out i z = some w' from hi]; exact Option.some_ne_none _) (e.symm ▸ hp)
  rw [E]
  apply MeasurableSet.iInter
  intro i
  exact ((eqOpt_borel (mo i) measurable_const).compl).imp
    (((memberBorel R hR).preimage (mq.prodMk (mw i))).imp
      ((largeList_measurable R hR).preimage (md.prodMk (mw i))))

theorem crossRight_residual {L : D × P → Padded} {R : D × Q → Padded}
    (hL : Measurable L) (hR : Measurable R) :
    {z | CrossRight L R z} ∈ residual ((D × P) × Q) := by
  apply comeager_of_comeager_sections (crossRight_borel hL hR).baireMeasurableSet
  apply Eventually.of_forall
  intro dp
  exact (eventually_countable_ball (denote_countable (L dp))).mpr fun w _ => by
    by_cases h : w ∈ largeList R dp.1
    · exact Eventually.of_forall (fun _ _ => h)
    · have h' : ∀ᵇ q : Q, w ∉ denote (R (dp.1,q)) := not_frequently.mp h
      exact h'.mono (fun _ he hw => (he hw).elim)

def swapPrivate : ((D × P) × Q) ≃ₜ ((D × Q) × P) :=
  (Homeomorph.prodAssoc D P Q).trans
    (((Homeomorph.refl D).prodCongr (Homeomorph.prodComm P Q)).trans (Homeomorph.prodAssoc D Q P).symm)

/-- The two markings retain the same actual shared coordinates, even
if their private coordinates and local column assignments differ. -/
theorem crossMarkings {L : D × P → Padded} {R : D × Q → Padded}
    (hL : Measurable L) (hR : Measurable R) :
    ∀ᵇ z : (D × P) × Q,
      denote (L z.1) ∩ denote (R (z.1.1,z.2)) ⊆ largeList L z.1.1 ∩ largeList R z.1.1 := by
  have hr := crossRight_residual hL hR
  have hl : ∀ᵇ z : (D × P) × Q, CrossRight R L (swapPrivate z) :=
    residual_preimage_of_openQuotientMap swapPrivate.isOpenQuotientMap (crossRight_residual hR hL)
  filter_upwards [hr,hl] with z r l
  rintro w ⟨hw,hw'⟩
  exact ⟨l w hw' hw, r w hw hw'⟩

/-- This last step applies when the *real* complementary row actions supply
zero–one at these local markings. It neither assumes nor repeats finite capture. -/
theorem crossMarkings_with_zero_one {L : D × P → Padded} {R : D × Q → Padded}
    (hL : Measurable L) (hR : Measurable R)
    (zeroL : ∀ d w, (∃ᵇ p : P, w ∈ denote (L (d,p))) → (∀ᵇ p : P, w ∈ denote (L (d,p))))
    (zeroR : ∀ d w, (∃ᵇ q : Q, w ∈ denote (R (d,q))) → (∀ᵇ q : Q, w ∈ denote (R (d,q)))) :
    ∀ᵇ z : (D × P) × Q,
      denote (L z.1) ∩ denote (R (z.1.1,z.2)) ⊆
        {w | (∀ᵇ p : P, w ∈ denote (L (z.1.1,p))) ∧ (∀ᵇ q : Q, w ∈ denote (R (z.1.1,q)))} := by
  filter_upwards [crossMarkings hL hR] with z hz
  intro w hw
  exact ⟨zeroL z.1.1 w (hz hw).1, zeroR z.1.1 w (hz hw).2⟩

end

end IU311NativeCross

#print axioms IU311NativeCross.largeList_measurable
#print axioms IU311NativeCross.crossRight_borel
#print axioms IU311NativeCross.crossMarkings
#print axioms IU311NativeCross.crossMarkings_with_zero_one

namespace IU311NativeCross

section

variable {D P Q Y Z : Type*}
  [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [PolishSpace D]
  [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [PolishSpace P] [Nonempty P]
  [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] [PolishSpace Q] [Nonempty Q]
  [TopologicalSpace Y] [PolishSpace Y] [Nonempty Y]
  [TopologicalSpace Z] [PolishSpace Z] [Nonempty Z]

omit [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [PolishSpace D]
  [MeasurableSpace P] [BorelSpace P] [Nonempty P] in
/-- The local conditional label genuinely projects through the private
marked coordinates and the remaining own tail. -/
theorem conditional_projects {T : (D × P) × Y → Padded} {L : D × P → Padded} {d : D}
    (read : ∀ᵇ p : P, ∀ w, w ∈ denote (L (d,p)) ↔ ∀ᵇ y : Y, w ∈ denote (T ((d,p),y)))
    {w : Cantor} (h : w ∈ largeList L d) :
    ∃ᵇ py : P × Y, w ∈ denote (T ((d,py.1),py.2)) := by
  by_contra bad
  have he : {py : P × Y | w ∉ denote (T ((d,py.1),py.2))} ∈ residual (P × Y) :=
    not_frequently.mp bad
  have sec := eventually_comeager_sections he
  have no : ∀ᵇ p : P, w ∉ denote (L (d,p)) := by
    filter_upwards [sec,read] with p hp hr
    intro hx
    have yes := (hr w).mp hx
    obtain ⟨y,hy,hn⟩ := (dense_of_mem_residual (yes.and hp)).nonempty
    exact hn hy
  exact (not_frequently.mpr no) h

/-- Exact local crossing of two independently marked lists. The inputs
are measurable padded enumerators for the individual complementary
conditional lists, with no common-label assumption. The final upgrade
uses the true shared-section zero–one law for the two original tails. -/
theorem literal_conditional_crossing {T : (D × P) × Y → Padded} {V : (D × Q) × Z → Padded}
    {L : D × P → Padded} {R : D × Q → Padded}
    (hL : Measurable L) (hR : Measurable R)
    (readL : ∀ᵇ d : D, ∀ᵇ p : P, ∀ w,
      w ∈ denote (L (d,p)) ↔ ∀ᵇ y : Y, w ∈ denote (T ((d,p),y)))
    (readR : ∀ᵇ d : D, ∀ᵇ q : Q, ∀ w,
      w ∈ denote (R (d,q)) ↔ ∀ᵇ z : Z, w ∈ denote (V ((d,q),z)))
    (zeroL : ∀ d w, (∃ᵇ py : P × Y, w ∈ denote (T ((d,py.1),py.2))) →
      (∀ᵇ py : P × Y, w ∈ denote (T ((d,py.1),py.2))))
    (zeroR : ∀ d w, (∃ᵇ qz : Q × Z, w ∈ denote (V ((d,qz.1),qz.2))) →
      (∀ᵇ qz : Q × Z, w ∈ denote (V ((d,qz.1),qz.2)))) :
    ∀ᵇ x : (D × P) × Q,
      denote (L x.1) ∩ denote (R (x.1.1,x.2)) ⊆
        {w | (∀ᵇ py : P × Y, w ∈ denote (T ((x.1.1,py.1),py.2))) ∧
          (∀ᵇ qz : Q × Z, w ∈ denote (V ((x.1.1,qz.1),qz.2)))} := by
  have good : ∀ᶠ x : (D × P) × Q in residual ((D × P) × Q),
      (∀ᵇ p : P, ∀ w, w ∈ denote (L (x.1.1,p)) ↔ ∀ᵇ y : Y, w ∈ denote (T ((x.1.1,p),y))) ∧
      (∀ᵇ q : Q, ∀ w, w ∈ denote (R (x.1.1,q)) ↔ ∀ᵇ z : Z, w ∈ denote (V ((x.1.1,q),z))) :=
    residual_preimage_of_openQuotientMap
      ((isOpenQuotientMap_fst : IsOpenQuotientMap (Prod.fst : D × P → D)).comp
        (isOpenQuotientMap_fst : IsOpenQuotientMap (Prod.fst : (D × P) × Q → D × P)))
      (readL.and readR)
  filter_upwards [crossMarkings hL hR,good] with x hx hv
  intro w hw
  exact ⟨zeroL _ _ (conditional_projects hv.1 (hx hw).1),
    zeroR _ _ (conditional_projects hv.2 (hx hw).2)⟩

end

end IU311NativeCross

#print axioms IU311NativeCross.conditional_projects
#print axioms IU311NativeCross.literal_conditional_crossing

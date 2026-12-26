import IU862NativeSectionMeasure

/-! Construct the actual positive-section bank from supplied physical
tail laws and pull positive row integrals to the degree extension test. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

def PositiveCut (M : Model.{u}) (c : M.obj) := ∃ q, M.mem q c

def PositivePrefixSet (M : Model.{u}) (K Law : M.obj) (n : N M) :=
  collect M fun r => M.mem r (RawSpace M n.v) ∧
    PositiveCut M (read M (read M Law n.v) (Section M n r K))

variable {Γ : Type u} {A : Ctx M Γ}

theorem vRawSpace {I : Γ → M.obj} (dI : V A I) : V A (fun t => RawSpace M (I t)) := by
  apply V.spec (r:=fun t S => ∀ z, M.mem z S ↔ Maps M (I t) (IU882.C M) z)
  · apply D.all
    exact ((V.last _).mem (V.last A).up).iff (dMapsVar dI.up.up (V.const _) (V.last _))
  · exact fun t C => ⟨fun h => M.ext _ _ fun z => (h z).trans (rawSpace_spec _ _).symm,
      by rintro rfl; exact rawSpace_spec _⟩

theorem dPositivePrefix (K Law : M.obj) {n : Γ → N M} {r : Γ → M.obj}
    (dn : Num A n) (dr : V A r) :
    D A (fun t => PositiveCut M (read M (read M Law (n t).v) (Section M (n t) (r t) K))) := by
  apply D.ex
  exact (V.last _).mem (((V.const Law).rd dn.up.v).rd (vSection dn.up dr.up (V.const K)))

theorem positivePrefix_spec (K Law : M.obj) (n : N M) (r : M.obj) :
    M.mem r (PositivePrefixSet M K Law n) ↔ M.mem r (RawSpace M n.v) ∧
      PositiveCut M (read M (read M Law n.v) (Section M n r K)) :=
  collect_spec _ (sep _ (dPositivePrefix K Law (Num.const n) (V.root M))) _

theorem vPositivePrefix (K Law : M.obj) {n : Γ → N M} (dn : Num A n) :
    V A (fun t => PositivePrefixSet M K Law (n t)) := by
  apply V.spec (r:=fun t S => ∀ r, M.mem r S ↔
    M.mem r (RawSpace M (n t).v) ∧
      PositiveCut M (read M (read M Law (n t).v) (Section M (n t) r K)))
  · apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    exact ((V.last _).mem (vRawSpace dn.up.up.v)).and (dPositivePrefix K Law dn.up.up (V.last _))
  · exact fun t S => ⟨fun h => M.ext _ _ fun z => (h z).trans (positivePrefix_spec K Law _ _).symm,
      by rintro rfl; exact positivePrefix_spec K Law _⟩

def PositivePrefixBank (M : Model.{u}) (K Law : M.obj) :=
  InternalGraph M M.omega (fun i => PositivePrefixSet M K Law (asN M i))

theorem positivePrefixBank_read (K Law : M.obj) (n : N M) :
    read M (PositivePrefixBank M K Law) n.v = PositivePrefixSet M K Law n := by
  have h : GraphOn M M.omega (PositivePrefixBank M K Law)
      (fun i => PositivePrefixSet M K Law (asN M i)) :=
    internal_graph_spec (vPositivePrefix K Law (Num.norm (V.root M)))
  rw [at_read h n.ok,asN_v]

theorem splice_restrict {n : N M} {p t : M.obj} (hp : M.mem p (RawSpace M n.v)) :
    Restrict M n.v (Splice M n p t) = p := by
  apply M.ext
  intro z
  rw [restrict_graph,((rawSpace_spec _ _).mp hp).1]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  let j : N M := ⟨i,nat_sub_omega n _ hi⟩
  change (z = M.ordered j.v (read M (Splice M n p t) j.v)) ↔ z = M.ordered j.v (read M p j.v)
  rw [splice_read,ite_eq_left (show j < n from hi)]

theorem splice_zero_raw {p t : M.obj} (ht : M.mem t (RawSpace M M.omega)) :
    Splice M 0 p t = t := by
  apply M.ext
  intro z
  rw [splice_graph,((rawSpace_spec _ _).mp ht).1]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  let j : N M := ⟨i,hi⟩
  change (z = M.ordered j.v (SpliceValue M 0 p t j.v)) ↔ z = M.ordered j.v (read M t j.v)
  rw [SpliceValue,asN_v,ite_eq_right (lt0 _),cut0]

theorem positive_root {K Law : M.obj} (sub : M.sub K (RawSpace M M.omega))
    (positive : PositiveCut M (read M (read M Law (0 : N M).v) K)) :
    M.mem M.empty (read M (PositivePrefixBank M K Law) (0 : N M).v) := by
  have e : Section M 0 M.empty K = K := by
    apply M.ext
    intro t
    rw [section_spec]
    exact ⟨fun ⟨h,a⟩ => splice_zero_raw h ▸ a,fun h => ⟨sub _ h,by rwa [splice_zero_raw (sub _ h)]⟩⟩
  rw [positivePrefixBank_read,positivePrefix_spec,e]
  refine ⟨(rawSpace_spec _ _).mpr ⟨?_,?_⟩,positive⟩
  · intro z
    exact ⟨fun k => (M.empty_spec _ k).elim,fun ⟨i,h,_⟩ => (M.empty_spec i h).elim⟩
  · exact fun i h => (M.empty_spec i h).elim

theorem positivePrefix_witnesses {K Law : M.obj}
    (emptyLaw : ∀ n : N M, read M (read M Law n.v) M.empty = M.empty) :
    PrefixWitnessesIn M (PositivePrefixBank M K Law) K := by
  intro n r h
  rw [positivePrefixBank_read,positivePrefix_spec] at h
  have ht : ∃ t, M.mem t (Section M n r K) := by
    apply Classical.byContradiction
    intro no
    have e : Section M n r K = M.empty := M.ext _ _ fun z =>
      ⟨fun g => (no ⟨z,g⟩).elim,fun g => (M.empty_spec z g).elim⟩
    obtain ⟨q,hq⟩ := h.2
    rw [e,emptyLaw] at hq
    exact M.empty_spec _ hq
  obtain ⟨t,e⟩ := ht
  obtain ⟨raw,f⟩ := (section_spec _ _ _ _).mp e
  exact ⟨Splice M n r t,f,(rawSpace_spec _ _).mp (splice_in_raw _ h.1 raw),splice_restrict h.1⟩

/-- The measurable positive support consequence for the actual
one-row integral. This applies to all admissible f on the one-row
space, not a compact or finite-prefix conclusion. -/
def IntegralPositiveSupport (M : Model.{u}) (Borel μ J : M.obj) :=
  ∀ f, PositiveCut M (read M J f) →
    ∃ E, M.mem E Borel ∧ PositiveCut M (read M μ E) ∧
      ∀ a, M.mem a E → M.mem a (RawSpace M (1 : N M).v) ∧ PositiveCut M (read M f a)

def DegreeOfRow (M : Model.{u}) (s : M.obj) := degree (view M (read M s (0 : N M).v))

/-- The representation's positive-image implication on the actual
one-row Borel law. Under equal-value representation it follows
by ruling out a full Borel set disjoint from the positive event. -/
def PositiveDegreeImages (M : Model.{u}) (Borel μ W : M.obj) :=
  ∀ E, M.mem E Borel → PositiveCut M (read M μ E) →
    Big M W (fun d => ∃ a, M.mem a E ∧ DegreeOfRow M a = d)

def OneRowProductIdentity (M : Model.{u}) (K Law J : M.obj) (n : N M) :=
  ∀ r, M.mem r (RawSpace M n.v) →
    read M (read M Law n.v) (Section M n r K) =
      read M J (SectionMass M 1 (read M Law (S n).v) (Section M n r K))

theorem one_row_eta {s : M.obj} (h : M.mem s (RawSpace M (1 : N M).v)) :
    Append M 0 M.empty (read M s (0 : N M).v) = s := by
  apply M.ext
  intro z
  rw [append_graph,((rawSpace_spec _ _).mp h).1]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  rcases (succ_mem_iff (0 : N M) i).mp hi with rfl|e
  · simp [AppValue]
  · exact (M.empty_spec _ e).elim

theorem append_represents {n : N M} {p r a y : M.obj}
    (g : RepresentsRows M n.v p r) (ha : M.mem a (C M)) (hy : degree (view M a) = y) :
    RepresentsRows M (S n).v (Append M n p y) (Append M n r a) := by
  constructor
  · apply maps_of_graph (append_graph _ _ _)
    intro i hi
    rcases (succ_mem_iff _ _).mp hi with rfl|h
    · simpa [AppValue] using ha
    · have ne : i ≠ n.v := fun q => ir n (show M.mem n.v n.v from q ▸ h)
      rw [AppValue,ite_eq_right ne]
      exact g.1.2 _ h
  · intro i hi
    rw [at_read (append_graph _ _ _) hi,at_read (append_graph _ _ _) hi]
    unfold AppValue
    rcases (succ_mem_iff _ _).mp hi with rfl|h
    · simpa using hy
    · have ne : i ≠ n.v := fun q => ir n (show M.mem n.v n.v from q ▸ h)
      rw [ite_eq_right ne,ite_eq_right ne]
      exact g.2 _ h

theorem restrict_raw_append {n : N M} {r a : M.obj}
    (hr : Maps M n.v (C M) r) : Restrict M n.v (Append M n r a) = r := by
  apply M.ext
  intro z
  rw [restrict_graph,hr.1]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  have ne : i ≠ n.v := fun q => ir n (show M.mem n.v n.v from q ▸ hi)
  rw [at_read (append_graph _ _ _) ((succ_mem_iff _ _).mpr (.inr hi)),AppValue,ite_eq_right ne]

/-- Supply the row marginal's actual positive-image and integral
support rules and the one-row slice identity. The conclusion
is on real raw prefixes and their actual degree extensions. -/
theorem rawLocalFull_of_section_product {K Law W Borel μ J : M.obj} {n : N M}
    (w : Ultra M (Deg M) W)
    (rowRepresentation : PositiveDegreeImages M Borel μ W)
    (support : IntegralPositiveSupport M Borel μ J)
    (identity : OneRowProductIdentity M K Law J n) :
    RawLocalFull M (PositivePrefixBank M K Law) W n := by
  intro p _ r good
  have h := good.2
  rw [positivePrefixBank_read,positivePrefix_spec] at h
  let f := SectionMass M 1 (read M Law (S n).v) (Section M n r K)
  have positive : PositiveCut M (read M J f) := by
    change PositiveCut M (read M J (SectionMass M 1 (read M Law (S n).v) (Section M n r K)))
    rw [← identity r h.1]
    exact h.2
  obtain ⟨E,e,hE,about⟩ := support f positive
  apply w.mono (rowRepresentation E e hE)
  rintro y _ ⟨s,hs,sy⟩
  have ⟨raw,ps⟩ := about s hs
  let a := read M s (0 : N M).v
  have ha := ((rawSpace_spec _ _).mp raw).2 _ (show (0 : N M) < 1 from next 0)
  refine ⟨Append M n r a,⟨append_represents good.1 ha sy,?_⟩,restrict_raw_append good.1.1⟩
  rw [positivePrefixBank_read,positivePrefix_spec]
  have origin : M.mem (Append M n r a) (RawSpace M (S n).v) :=
    (rawSpace_spec _ _).mpr ((append_represents good.1 ha sy).1)
  refine ⟨origin,?_⟩
  change PositiveCut M (read M (SectionMass M 1 (read M Law (S n).v) (Section M n r K)) s) at ps
  rw [sectionMass_read _ _ _ _ raw,← one_row_eta raw,section_one_row n ha] at ps
  exact ps


/-- The actual compact positive sections, with their one-row product
identities and positive-image representation, produce the full
internal prefix cover. The law inputs are only analytic APIs. -/
theorem prefix_cover_from_section_laws (ad : AD M) {K O Law A Q W : M.obj}
    (sub : M.sub K (RawSpace M M.omega)) (closed : CodedClosedRows M K O)
    (positive : PositiveCut M (read M (read M Law (0 : N M).v) K))
    (emptyLaw : ∀ n : N M, read M (read M Law n.v) M.empty = M.empty)
    (inEvent : ProjectsInto M K A)
    (weights : ∀ n : N M, Ultra M (Arrays M n.v) (read M Q n.v))
    (factors : ∀ n : N M, Ultra M (Deg M) (read M W n.v))
    (product : ∀ n : N M, ExtendLaw M n (read M Q n.v) (read M W n.v) (read M Q (S n).v))
    (row : ∀ n : N M, ∃ Borel μ J, PositiveDegreeImages M Borel μ (read M W n.v) ∧
      IntegralPositiveSupport M Borel μ J ∧ OneRowProductIdentity M K Law J n) :
    FullPrefixCover M Q A (RawTestBank M (PositivePrefixBank M K Law)) := by
  apply cover_of_raw_compact_sections ad (positive_root sub positive) (rowClosed_of_coded_negative closed)
    (positivePrefix_witnesses emptyLaw) inEvent weights factors product
  intro n
  obtain ⟨_,_,_,representation,positiveSupport,identity⟩ := row n
  exact rawLocalFull_of_section_product (factors n) representation positiveSupport identity

end IU862.Native.Iteration.Raw
end

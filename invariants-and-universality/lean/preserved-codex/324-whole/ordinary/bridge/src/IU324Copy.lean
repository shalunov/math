import SharpMultiplicities
import IU311OrdinaryWhole

/-! Translation of §3.1.1 on the actual §3.2.4 carriers. -/

open Set Function InvariantsUniversality.GregoryFragment
open IU311FiniteSymbols IU311OrdinalReadout IU311Omit IU311OrdinaryWhole
open scoped IU311FiniteSymbols Classical
namespace IU324.Copy
noncomputable section

local instance blankBorel : BorelSpace (Unit ⊕ Cantor) := by
  constructor
  apply le_antisymm
  · intro S h
    obtain ⟨hl,hr⟩ := measurableSet_sum_iff.mp h
    let : MeasurableSpace (Unit ⊕ Cantor) := borel _
    let : BorelSpace (Unit ⊕ Cantor) := ⟨rfl⟩
    have e : S = Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
      ext x
      cases x <;> simp [Subsingleton.elim (α := Unit) _ ()]
    rw [e]
    exact (Topology.IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.mpr hl).union
      (Topology.IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.mpr hr)
  · apply MeasurableSpace.generateFrom_le
    intro S h
    exact measurableSet_sum_iff.mpr ⟨(IsOpen.preimage continuous_inl h).measurableSet,
      (IsOpen.preimage continuous_inr h).measurableSet⟩

def toCE (q : Padded) : CE.Padding.Stream :=
  fun n => Sum.swap (Equiv.optionEquivSumPUnit.{0} Cantor (q n))

def fromCE (q : CE.Padding.Stream) : Padded :=
  fun n => Sum.elim (fun _ => none) some (q n)

theorem toCE_read (q : Padded) : CE.Padding.unpack (toCE q) = denote q := by
  ext r
  apply exists_congr
  intro i
  unfold toCE
  cases h : q i <;> simp [Equiv.optionEquivSumPUnit]

theorem fromCE_read (q : CE.Padding.Stream) : denote (fromCE q) = CE.Padding.unpack q := by
  ext r
  apply exists_congr
  intro i
  unfold fromCE
  cases h : q i <;> simp

theorem toCE_measurable : Measurable toCE := by
  have h : Measurable (Equiv.optionEquivSumPUnit.{0} Cantor) := comap_measurable _
  have k : Measurable (Sum.swap : Cantor ⊕ Unit → Unit ⊕ Cantor) :=
    measurable_fun_sum measurable_inr measurable_inl
  exact Measurable.of_eval fun i => k.comp (h.comp (measurable_pi_apply i))

theorem fromCE_measurable : Measurable fromCE :=
  Measurable.of_eval fun i => (measurable_const.sumElim measurable_some).comp
    (measurable_pi_apply i)

theorem shape_exact {ι : Type} (S : ι → Set Cantor) :
    CE.shape S = insert ∅ (range (meetColumn S)) := by
  ext A
  constructor
  · intro h
    refine h _ (Or.inl rfl) (Or.inr ⟨∅,?_⟩) ?_ ?_
    · ext i
      simp [meetColumn]
    · rintro _ _ (rfl | ⟨F,rfl⟩) (rfl | ⟨G,rfl⟩)
      · exact Or.inl (Set.empty_inter _)
      · exact Or.inl (Set.empty_inter _)
      · exact Or.inl (Set.inter_empty _)
      · exact Or.inr ⟨F ∪ G,meetColumn_union S F G⟩
    · intro r
      refine Or.inr ⟨{r},?_⟩
      ext i
      simp [meetColumn]
  · rintro (rfl | ⟨F,rfl⟩) U h0 h1 hi hp
    · exact h0
    · induction F using Finset.induction_on with
      | empty =>
        have e : meetColumn S ∅ = univ := by ext i; simp [meetColumn]
        exact e.symm ▸ h1
      | @insert x F _ ih =>
        rw [meetColumn_insert]
        exact hi _ _ (hp x) ih

theorem sh_exact {n : ℕ} (s : Fin n → Xh) : CE.sh s = shape s :=
  shape_exact _

theorem preserves {e : Xh ↪ X} (h : ∀ n (s : Fin n → Xh),
    insert ∅ (range (meetColumn (fun i => (e (s i)).val))) = shape s) :
    CE.Preserves e := by
  intro ι _ s
  let _ := Fintype.ofFinite ι
  let q := Fintype.equivFin ι
  let s' := s ∘ q.symm
  have eq : CE.sh (CE.forget ∘ e ∘ s') = CE.sh s' :=
    (sh_exact _).trans ((h _ s').trans (sh_exact _).symm)
  have key : s' ∘ q = s := funext fun i => congrArg s (q.symm_apply_apply i)
  rw [← key]
  change CE.shape ((fun i => (e (s' i)).val) ∘ q) = CE.shape ((fun i => (s' i).val) ∘ q)
  rw [CE.shape_reindex,CE.shape_reindex]
  exact congrArg (Set.image (fun A => q ⁻¹' A)) eq

theorem copy {J K : Type} {n : J → ℕ} {T : J → Type} {g : ∀ j, Tuple (n j) → T j}
    {m : K → ℕ} {H : ∀ k, ListObservation (m k)} {e : Xh ↪ X} {M : Set Cantor}
    (h : PrintedZFC n T g H e M) : CE.IsCopy e := by
  obtain ⟨L,hl,eq⟩ := h.borel
  refine ⟨e.injective,preserves h.shapes,toCE ∘ L ∘ fromCE,?_,?_⟩
  · rw [← BorelSpace.measurable_eq (α := CE.Padding.Stream)]
    exact toCE_measurable.comp (hl.comp fromCE_measurable)
  · intro z S hz
    rw [comp_apply,comp_apply,toCE_read,eq]
    exact congrArg (fun s : Xh => (e s).val) (Subtype.ext ((fromCE_read z).trans hz))

def flag {n : ℕ} (P : (Fin n → CE.Large) → Prop) (s : Tuple n) : Bool :=
  decide (P s)

theorem flag_readable {n : ℕ} {P : (Fin n → CE.Large) → Prop} (hp : CE.BorelTest P) :
    readable (flag P) := by
  obtain ⟨W,hW,eq⟩ := hp
  let : BorelSpace (ℕ → Unit ⊕ CE.C) := inferInstanceAs (BorelSpace CE.Padding.Stream)
  rw [← BorelSpace.measurable_eq (α := CE.Enum (Fin n))] at hW
  let conv : PaddedTuple n → CE.Enum (Fin n) := fun q i => toCE (q i)
  have hm : Measurable conv :=
    Measurable.of_eval fun i => toCE_measurable.comp (measurable_pi_apply i)
  have flip (q : PaddedTuple n) (s : Tuple n) (hs : Presents q s) :
      conv q ∈ W ↔ P s :=
    eq (conv q) s (funext fun i => (toCE_read (q i)).trans (hs i))
  refine ⟨to_countable _,fun b => ?_⟩
  let B := if b then conv ⁻¹' W else (conv ⁻¹' W)ᶜ
  have hb : MeasurableSet B := by
    cases b
    · exact (hW.preimage hm).compl
    · exact hW.preimage hm
  have key (q : PaddedTuple n) (s : Tuple n) (hs : Presents q s) :
      q ∈ B ↔ flag P s = b := by
    cases b <;> simp [B,flag,flip q s hs]
  have he : fiberRead (flag P) b = {q | IU311NativeList.Valid q} ∩ B := by
    ext q
    constructor
    · rintro ⟨s,hs,hb'⟩
      exact ⟨(IU311NativeList.valid_iff q).mpr ⟨s,hs⟩,(key q s hs).mpr hb'⟩
    · rintro ⟨h,hb'⟩
      obtain ⟨s,hs⟩ := (IU311NativeList.valid_iff q).mp h
      exact ⟨s,hs,(key q s hs).mp hb'⟩
  rw [he]
  exact IU311NativeList.valid_borel.inter hb

/-- Actual binary test specialization with distinct arguments and a
single Borel lift, allowing a different arity at each index. -/
theorem colors : CE.ColorCopy := by
  intro I inst n _ P hp
  obtain ⟨e,M,h⟩ := printed_3_1_1_ordinary n (fun _ => Bool) (fun _ => false)
    (fun i => flag (P i)) (fun i => flag_readable (hp i)) (fun _ : Empty => 1)
    (fun _ => Nat.zero_lt_one) (fun i => i.elim)
  refine ⟨e,copy h,?_⟩
  intro i s t hs ht eq
  have k := h.ordinals i ⟨s,hs⟩ ⟨t,ht⟩ ((sh_exact s).symm.trans (eq.trans (sh_exact t)))
  change decide (P i (e ∘ s)) = decide (P i (e ∘ t)) at k
  simpa only [decide_eq_true_eq] using congrArg (fun b : Bool => b = true) k |>.to_iff

theorem unary_input (h : CE.Large → CE.Small) (hl : ListLift h) :
    ∃ H : ListObservation 1, ∀ s, H.value s = h (s 0) := by
  obtain ⟨L,hL,eq⟩ := hl
  rw [← BorelSpace.measurable_eq (α := CE.Padding.Stream)] at hL
  refine ⟨⟨fun s => h (s 0),fun q => fromCE (L (toCE (q 0))),?_,?_⟩,fun _ => rfl⟩
  · exact fromCE_measurable.comp (hL.comp (toCE_measurable.comp (measurable_pi_apply 0)))
  · intro q t ht
    exact (fromCE_read _).trans (eq _ (t 0) ((toCE_read _).trans (ht 0)))

/-- The disjoint decomposition is taken on the actual output labels,
using the original support definition of §3.1.1. -/
theorem unary : UnaryFree := by
  intro h hl
  obtain ⟨H,hH⟩ := unary_input h hl
  obtain ⟨e,M,he⟩ := printed_3_1_1_ordinary (fun _ : Empty => 1) (fun _ => Bool)
    (fun _ => false) (fun i => i.elim) (fun i => i.elim)
    (fun _ : Unit => 1) (fun _ => Nat.zero_lt_one) (fun _ => H)
  let A := fun s : Xh => (h (e s)).val
  let B := Core (m := fun _ : Unit => 1) (fun _ => H) e
  have law : UnaryLaw A B := by
    have k := he.unary (.inl ()) rfl
    have eq : unOut (IU311BooleanCells.extendLists (m := fun _ : Unit => 1) (fun _ => H))
        e (.inl ()) rfl = A := by
      ext s w
      exact Set.ext_iff.mp (congrArg Subtype.val (hH
        ((IU311UnaryBlocks.unaryTuple (n := 1) rfl s).trans e))) w
    rw [eq] at k
    exact k
  refine ⟨e,copy he,block A B,?_,?_⟩
  · intro F G w hw hv
    exact (hw.2.trans hv.2.symm |> Finset.coe_inj.mp)
  · intro S w
    change w ∈ A S ↔ _
    rw [law.pieces]
    simp only [mem_iUnion,exists_prop]

end
end IU324.Copy

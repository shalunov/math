import Names1633
import RealCount1633

/-! Internal cardinality at the level of the public graph predicates.
The named set R is the full powerset of the checked natural numbers.
The same functional-graph and coverage predicates as in §16.3.1 are
used in both directions. Graphs may have irrelevant pairs. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1633.Names
open Cardinal IU1631 IU1632 EastonBV EastonBV.Name EastonBV.SetFormula
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

def AllReals (R : Name B) : Prop :=
  ∀ x : Name B, mem x R = sub x (check (roster NatKey))

def Onto (A J : Name B) : Prop :=
  ∃ G : Name B, bankFunctionTruth A J G = ⊤ ∧ bankCoverageTruth A J G = ⊤

def NamedContinuum (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) : Prop :=
  (cardinalCollapseTruth κ : B) = ⊥ ∧
  ∃ R : Name B, AllReals R ∧ Raw.smallValue R κ = ⊤ ∧ Onto (check (ordPreset κ.ord)) R

theorem full_range {f : Color κ → RealName B} (hf : Function.Surjective f) :
    AllReals (namedFamilyValues (fun i => real (f i))) := by
  intro x
  rw [range_mem]
  apply le_antisymm
  · refine iSup_le fun i => ?_
    have hs : beq x (real (f i)) ≤ sub x (real (f i)) := by
      rw [beq_iff]; exact inf_le_left
    have ht : beq x (real (f i)) ≤ sub (real (f i)) (check (roster NatKey)) :=
      le_top.trans (subset_typed _).ge
    exact le_iInf fun j => le_himp_iff.mpr
      ((le_inf inf_le_left (sub_apply hs j)).trans (mem_congr_set ht))
  · obtain ⟨i,hi⟩ := hf (stream x)
    exact le_iSup_of_le i (by rw [hi]; exact normalize_real le_rfl)

theorem small_reals (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) (hs : #B ≤ κ) :
    ∃ R : Name B, AllReals R ∧ Raw.smallValue R κ = ⊤ := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp
    ((realNameBound hp hs).trans_eq (mk_ord_toType κ).symm)
  have hf := (Function.leftInverse_invFun e.injective).surjective
  exact ⟨_,full_range hf,range_small _ (zeroColor hκ)⟩

/-- The inverse graph of the distinct reals covers κ. -/
theorem onto_of_lower {R : Name B} (hr : AllReals R) (hl : Lower B κ) :
    Onto (check (ordPreset κ.ord)) R := by
  obtain ⟨r,hd⟩ := hl
  let G : Name B := .sup (Color κ) (fun i => pair (real (r i)) (checked B i)) (fun _ => ⊤)
  have atG (x y : Name B) : mem (pair x y) G =
      ⨆ i, beq x (real (r i)) ⊓ beq y (checked B i) := by
    change (⨆ i, (⊤ : B) ⊓ beq (pair x y) (pair (real (r i)) (checked B i))) = _
    simp only [top_inf_eq,canonicalPair_beq_eq]
  have single (x y z : Name B) : mem (pair x y) G ⊓ mem (pair x z) G ≤ beq y z := by
    rw [atG,atG,iSup_inf_eq]
    refine iSup_le fun i => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun j => ?_
    rcases eq_or_ne i j with rfl | hij
    · exact (inf_le_inf inf_le_right (inf_le_right.trans_eq (beq_symm _ _))).trans
        (beq_trans _ _ _)
    · have h : beq x (real (r i)) ⊓ beq x (real (r j)) = ⊥ :=
        hd i j hij _ (real_eq.mp ((inf_le_inf (beq_symm _ _).le le_rfl).trans
          (beq_trans _ _ _)))
      exact ((inf_le_inf inf_le_left inf_le_left).trans_eq h).trans bot_le
  refine ⟨G,top_unique ?_,top_unique ?_⟩
  · exact le_iInf fun i => le_himp_iff.mpr (le_iInf fun a =>
      le_himp_iff.mpr (le_iInf fun b => le_himp_iff.mpr
        (le_himp_iff.mpr (inf_le_right.trans (single i a b)))))
  · refine le_iInf fun a => le_himp_iff.mpr ?_
    rw [top_inf_eq,checkedRoster_mem]
    refine iSup_le fun i => le_iSup_of_le (real (r i)) ?_
    rw [hr,atG]
    exact le_inf (le_top.trans (subset_typed _).ge)
      (le_iSup_of_le i (by rw [beq_refl,top_inf_eq]; exact le_rfl))

/-- Recover one real on the entire unit for each checked ordinal.
Functionality excludes agreement on every positive region. -/
theorem lower_of_onto {R : Name B} (hr : AllReals R)
    (ho : Onto (check (ordPreset κ.ord)) R) : Lower B κ := by
  obtain ⟨G,hg,hc⟩ := ho
  have pre (i : Color κ) : ∃ x : Name B, mem x R = ⊤ ∧ mem (pair x (checked B i)) G = ⊤ := by
    have h := le_himp_iff.mp (hc.ge.trans (iInf_le _ (checked B i)))
    rw [top_inf_eq,show mem (checked B i) (check (ordPreset κ.ord)) = ⊤ from
      checkedRoster_mem_at κ.ord i] at h
    obtain ⟨x,hx⟩ := Raw.maximum (fun x => mem x R ⊓ mem (pair x (checked B i)) G)
      (predicate_inf (fun x y => mem_congr_item x y R) (predicate_graph _ _))
    exact ⟨x,top_unique ((h.trans_eq hx.symm).trans inf_le_left),
      top_unique ((h.trans_eq hx.symm).trans inf_le_right)⟩
  choose x hx he using pre
  have norm (i : Color κ) : (⊤ : B) ≤ beq (x i) (real (stream (x i))) :=
    normalize_real ((hx i).ge.trans_eq (hr _))
  refine ⟨fun i => stream (x i),fun i j hij p hp => ?_⟩
  have heq : p ≤ beq (x i) (x j) :=
    (le_inf ((le_inf (le_top.trans (norm i)) (real_eq.mpr hp)).trans (beq_trans _ _ _))
      (le_top.trans ((norm j).trans_eq (beq_symm _ _)))).trans (beq_trans _ _ _)
  have hi : p ≤ mem (pair (x j) (checked B i)) G :=
    (le_inf heq (le_top.trans (he i).ge)).trans (predicate_graph _ _ _ _)
  have h := hg.ge.trans (iInf_le _ (x j))
  rw [hx,top_himp] at h
  have hu := h.trans (iInf_le _ (checked B i))
  rw [show mem (checked B i) (check (ordPreset κ.ord)) = ⊤ from
    checkedRoster_mem_at κ.ord i,top_himp] at hu
  have hv := hu.trans (iInf_le _ (checked B j))
  rw [show mem (checked B j) (check (ordPreset κ.ord)) = ⊤ from
    checkedRoster_mem_at κ.ord j,top_himp] at hv
  have h' := le_himp_iff.mp hv
  rw [top_inf_eq,distinct hij] at h'
  exact bot_unique ((le_inf hi (le_top.trans (he j).ge)).trans h')

theorem continuum_iff [Nontrivial B] (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ)
    (hc : CCC B) (hd : DensityLE B κ) : Continuum B κ ↔ NamedContinuum B κ := by
  have tr := (((exactTransfer κ hκ).1 B).2.2 hd).2 hc hp
  constructor
  · rintro ⟨hn,hl,_⟩
    obtain ⟨R,hr,hs⟩ := small_reals hκ hp tr.size
    exact ⟨hn,R,hr,hs,onto_of_lower hr hl⟩
  · rintro ⟨hn,R,hr,_,ho⟩
    exact ⟨hn,lower_of_onto hr ho,upperOfSize hp tr.size⟩

end IU1633.Names
end

#print axioms IU1633.Names.full_range
#print axioms IU1633.Names.small_reals
#print axioms IU1633.Names.onto_of_lower
#print axioms IU1633.Names.lower_of_onto
#print axioms IU1633.Names.continuum_iff

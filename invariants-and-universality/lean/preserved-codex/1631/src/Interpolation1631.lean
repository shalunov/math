import Semantics1631

/-! §16.3.1. Ascent at a single decoder. Both input and output use
actual names. An input can be new on the complement of the join
of the ground agreement regions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1631
open Cardinal EastonBV EastonBV.Name IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

theorem distinct {a b : Color κ} (h : a ≠ b) :
    beq (checked B a) (checked B b) = ⊥ := by
  classical
  unfold checked
  rw [check_beq, ite_eq_right (fun e => h (ordLabel_inj _ _ _ e))]

def region (t : I → Name B) (a : I → Color κ) : B :=
  ⨅ i, beq (t i) (checked B (a i))

theorem region_apart (t : I → Name B) {a b : I → Color κ} (h : a ≠ b) :
    Disjoint (region t a) (region t b) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply disjoint_iff_inf_le.mpr
  have ha : region t a ≤ beq (checked B (a i)) (t i) :=
    (iInf_le _ i).trans_eq (beq_symm _ _)
  have hb : region t b ≤ beq (t i) (checked B (b i)) := iInf_le _ i
  exact (inf_le_inf ha hb).trans ((beq_trans _ _ _).trans_eq (distinct hi))

def branches (κ : Cardinal.{u}) (t : I → Name B) : Index B (Option (I → Color κ)) where
  piece := fun z => z.elim (⨆ a : I → Color κ, region t a)ᶜ (region t)
  total := by
    refine top_unique ?_
    rw [← sup_compl_eq_top (x := ⨆ a : I → Color κ, region t a)]
    exact sup_le (iSup_le fun a => le_iSup_of_le (some a) le_rfl)
      (le_iSup_of_le none le_rfl)
  apart := by
    intro i j h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact disjoint_compl_left.mono le_rfl (le_iSup (fun b : I → Color κ => region t b) _)
    · exact disjoint_compl_right.mono (le_iSup (fun b : I → Color κ => region t b) _) le_rfl
    · exact region_apart t (fun e => h (congrArg some e))

theorem region_congr {t s : I → Name B} {p : B} (h : p ≤ beq (graph t) (graph s))
    (a : I → Color κ) : p ⊓ region t a ≤ region s a := by
  rw [beq_symm, graph_eq] at h
  exact le_iInf fun i => (inf_le_inf (h.trans (iInf_le _ i)) (iInf_le _ i)).trans
    (beq_trans _ _ _)

theorem branches_congr {t s : I → Name B} {p : B} (h : p ≤ beq (graph t) (graph s))
    (a : Option (I → Color κ)) :
    p ⊓ (branches κ t).piece a ≤ (branches κ s).piece a := by
  cases a with
  | some a => exact region_congr h a
  | none =>
    change p ⊓ (⨆ a : I → Color κ, region t a)ᶜ ≤ (⨆ a : I → Color κ, region s a)ᶜ
    refine le_compl_iff_disjoint_right.mpr (disjoint_iSup_iff.mpr fun a => ?_)
    apply disjoint_iff_inf_le.mpr
    have h' := region_congr (h.trans_eq (beq_symm _ _)) a
    exact (le_inf (inf_le_left.trans inf_le_right)
      (((inf_le_inf_right _ inf_le_left).trans h').trans (le_iSup _ a))).trans
      compl_inf_eq_bot.le

variable (d : Color κ) (f : (I → Color κ) → Index B (Color κ))

def branchValue (a : Option (I → Color κ)) : Name B :=
  a.elim (checked B d) (fun b => denote (f b))

def output (t : I → Name B) : Name B :=
  mix (branches κ t).piece (branchValue d f)

theorem output_at (t : I → Name B) (a : Option (I → Color κ)) :
    (branches κ t).piece a ≤ beq (output d f t) (branchValue d f a) :=
  mix_at _ _ (fun _ _ ne => (branches κ t).apart ne) a

theorem output_mem (t : I → Name B) :
    mem (output d f t) (check (ordPreset κ.ord)) = ⊤ := by
  apply top_unique
  refine (branches κ t).total.ge.trans (iSup_le fun a => ?_)
  have hm : mem (branchValue d f a) (check (ordPreset κ.ord)) = ⊤ := by
    cases a with
    | none => exact checkedRoster_mem_at _ d
    | some b => exact denote_mem (f b)
  exact (le_inf ((output_at d f t a).trans_eq (beq_symm _ _)) (le_top.trans hm.ge)).trans
    (mem_congr_item _ _ _)

theorem output_congr {t s : I → Name B} {p : B} (h : p ≤ beq (graph t) (graph s)) :
    p ≤ beq (output d f t) (output d f s) := by
  have e : p = ⨆ a, p ⊓ (branches κ t).piece a := by
    rw [← inf_iSup_eq, Index.total, inf_top_eq]
  rw [e]
  refine iSup_le fun a => ?_
  have hs := (branches_congr h a).trans (output_at d f s a)
  exact (le_inf (inf_le_right.trans (output_at d f t a))
    (hs.trans_eq (beq_symm _ _))).trans (beq_trans _ _ _)

/-- Small graph containing a representative for every possible new tuple.
The domain of the indexing family is small because it consists of partitions. -/
def interpolate : Name B :=
  .sup (I → Index B (Color κ)) (fun x =>
    let t := fun i => denote (x i)
    pair (graph t) (output d f t)) (fun _ => ⊤)

theorem interpolate_at (t : I → Name B) (y : Name B) :
    atTuple (interpolate d f) t y = ⨆ x : I → Index B (Color κ),
      beq (graph t) (graph (fun i => denote (x i))) ⊓
      beq y (output d f (fun i => denote (x i))) := by
  change (⨆ x : I → Index B (Color κ), (⊤ : B) ⊓ beq (pair (graph t) y)
    (pair (graph (fun i => denote (x i))) (output d f (fun i => denote (x i))))) = _
  simp only [top_inf_eq, canonicalPair_beq_eq]

theorem interpolate_unique (t : I → Name B) (y : Name B) :
    atTuple (interpolate d f) t y ≤ beq y (output d f t) := by
  rw [interpolate_at]
  refine iSup_le fun x => ?_
  exact (le_inf inf_le_right
    ((output_congr d f inf_le_left).trans_eq (beq_symm _ _))).trans (beq_trans _ _ _)

theorem interpolate_total (t : I → Name B) :
    tupleType κ t ≤ atTuple (interpolate d f) t (output d f t) := by
  let x (i : I) := complete d (tupleType κ t) (t i) (iInf_le _ i)
  have h : tupleType κ t ≤ beq (graph t) (graph (fun i => denote (x i))) := by
    rw [graph_eq]
    exact le_iInf fun i => complete_at d _ _ _
  rw [interpolate_at]
  exact le_iSup_of_le x (le_inf h (output_congr d f h))

theorem interpolate_typed (D : Name B) (hD : beq D (interpolate d f) = ⊤) :
    decoderTruth I κ D = ⊤ := by
  have eq (t : I → Name B) (y : Name B) :
      atTuple D t y = atTuple (interpolate d f) t y := by
    apply le_antisymm
    · exact transport (le_top.trans hD.ge) (fun _ => le_top.trans (beq_refl _).ge)
        (le_top.trans (beq_refl _).ge) le_rfl
    · exact transport (le_top.trans (hD.ge.trans_eq (beq_symm _ _)))
        (fun _ => le_top.trans (beq_refl _).ge) (le_top.trans (beq_refl _).ge) le_rfl
  unfold decoderTruth
  simp only [eq]
  refine top_unique (le_iInf fun t => le_himp_iff.mpr ?_)
  rw [top_inf_eq]
  refine le_inf (le_iSup_of_le (output d f t)
    (le_inf (le_top.trans (output_mem d f t).ge) (interpolate_total d f t))) ?_
  refine le_iInf fun y => le_iInf fun z => le_himp_iff.mpr ?_
  exact (le_inf (inf_le_right.trans (inf_le_left.trans (interpolate_unique d f t y)))
    (inf_le_right.trans (inf_le_right.trans ((interpolate_unique d f t z).trans_eq
      (beq_symm _ _))))).trans (beq_trans _ _ _)

/-- The ground branches interpret the prescribed ordinal names,
with the default on their entire complement. -/
theorem interpolate_spec (t : I → Name B) :
    (∀ a, region t a ≤ beq (output d f t) (denote (f a))) ∧
    (⨆ a : I → Color κ, region t a)ᶜ ≤ beq (output d f t) (checked B d) :=
  ⟨fun a => output_at d f t (some a), output_at d f t none⟩

theorem interpolate_ground (a : I → Color κ) :
    atTuple (interpolate d f) (fun i => checked B (a i)) (denote (f a)) = ⊤ := by
  let t := fun i => checked B (a i)
  have ht : (⊤ : B) ≤ tupleType κ t := le_iInf fun i => (checkedRoster_mem_at _ (a i)).ge
  have hr : (⊤ : B) ≤ region t a := le_iInf fun _ => (beq_refl _).ge
  exact top_unique (transport (beq_refl _).ge (fun _ => (beq_refl _).ge)
    (hr.trans ((interpolate_spec d f t).1 a)) (ht.trans (interpolate_total d f t)))

end IU1631

#print axioms IU1631.interpolate_typed
#print axioms IU1631.interpolate_spec
#print axioms IU1631.interpolate_ground

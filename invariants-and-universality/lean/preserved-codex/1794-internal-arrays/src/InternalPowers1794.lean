import IUPrintedMissingFaceTables1794

/-! Full internal power, product and function sets, for arbitrary names. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable {a b f x y : Name B}

def cut (a : Name B) (p : Name B → B) : Name B :=
  indicator a fun i => a.weight i ⊓ p (a.item i)

theorem mem_cut (a x : Name B) {p : Name B → B}
    (h : ∀ y z, beq y z ⊓ p y ≤ p z) : mem x (cut a p) = mem x a ⊓ p x := by
  change (⨆ i : a.idx, (a.weight i ⊓ p (a.item i)) ⊓ beq x (a.item i)) = _
  unfold mem
  rw [iSup_inf_eq]
  refine iSup_congr fun i => le_antisymm (le_inf (inf_le_inf_right _ inf_le_left) ?_)
    (le_inf (le_inf (inf_le_left.trans inf_le_left) ?_) (inf_le_left.trans inf_le_right))
  · exact (le_inf (inf_le_right.trans_eq (beq_symm _ _))
      (inf_le_left.trans inf_le_right)).trans (h _ _)
  · exact (inf_le_inf_right _ inf_le_right).trans (h _ _)

def powers (a : Name B) : Name B :=
  namedFamilyValues (fun d : a.idx → B => indicator a (fun i => a.weight i ⊓ d i))

theorem mem_powers (x a : Name B) : mem x (powers a) = sub x a := by
  change (⨆ d : a.idx → B, ⊤ ⊓ beq x (indicator a (fun i => a.weight i ⊓ d i))) = _
  simp only [top_inf_eq]
  apply le_antisymm
  · refine iSup_le fun d => ?_
    let v := indicator a (fun i => a.weight i ⊓ d i)
    have hv : (⊤ : B) ≤ sub v a := by
      refine le_iInf fun i => le_himp_iff.mpr ?_
      change ⊤ ⊓ (a.weight i ⊓ d i) ≤ mem (a.item i) a
      exact le_iSup_of_le i (le_inf (inf_le_right.trans inf_le_left)
        (le_top.trans (beq_refl _).ge))
    rw [subset_formula]
    refine le_iInf fun z => le_himp_iff.mpr ?_
    have h : beq x v ⊓ mem z x ≤ mem z v :=
      mem_congr_set ((beq_iff _ _).le.trans inf_le_left)
    exact (le_inf le_top h).trans (mem_congr_set hv)
  · exact le_iSup_of_le (fun i => mem (a.item i) x) (normalize_subset le_rfl)

def product (a b : Name B) : Name B :=
  .sup (a.idx × b.idx) (fun z => pair (a.item z.1) (b.item z.2))
    (fun z => a.weight z.1 ⊓ b.weight z.2)

theorem mem_product (z a b : Name B) : mem z (product a b) =
    ⨆ x : Name B, ⨆ y : Name B, (mem x a ⊓ mem y b) ⊓ beq z (pair x y) := by
  have item (u : Name B) (i : u.idx) : u.weight i ≤ mem (u.item i) u :=
    le_iSup_of_le i (le_inf le_rfl (le_top.trans (beq_refl _).ge))
  apply le_antisymm
  · exact iSup_le fun i => le_iSup_of_le (a.item i.1) (le_iSup_of_le (b.item i.2)
      (inf_le_inf_right _ (inf_le_inf (item _ _) (item _ _))))
  · refine iSup_le fun x => iSup_le fun y => ?_
    unfold mem
    rw [iSup_inf_eq,iSup_inf_eq]
    refine iSup_le fun i => ?_
    rw [inf_iSup_eq,iSup_inf_eq]
    refine iSup_le fun j => le_iSup_of_le (i,j) (le_inf ?_ ?_)
    · exact inf_le_left.trans (inf_le_inf inf_le_left inf_le_left)
    · exact (le_inf inf_le_right (inf_le_left.trans (pair_congr
        (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))).trans
        (beq_trans _ _ _)

theorem pair_mem_product (x y a b : Name B) :
    mem (pair x y) (product a b) = mem x a ⊓ mem y b := by
  rw [mem_product]
  apply le_antisymm
  · refine iSup_le fun u => iSup_le fun v => ?_
    rw [canonicalPair_beq_eq,beq_symm x,beq_symm y]
    exact le_inf ((le_inf (inf_le_right.trans inf_le_left)
      (inf_le_left.trans inf_le_left)).trans (mem_congr_item _ _ _))
      ((le_inf (inf_le_right.trans inf_le_right)
        (inf_le_left.trans inf_le_right)).trans (mem_congr_item _ _ _))
  · exact le_iSup_of_le x (le_iSup_of_le y (le_inf le_rfl (le_top.trans (beq_refl _).ge)))

def functional (a b f : Name B) : B :=
  ⨅ x, mem x a ⇨ ((⨆ y, mem y b ⊓ mem (pair x y) f) ⊓
    ⨅ y, ⨅ z, (mem (pair x y) f ⊓ mem (pair x z) f) ⇨ beq y z)

theorem functional_congr (a b f g : Name B) :
    beq f g ⊓ functional a b f ≤ functional a b g := by
  rw [beq_iff]
  refine le_iInf fun x => le_himp_iff.mpr ?_
  have ht := (inf_le_inf_right (mem x a) (show (sub f g ⊓ sub g f) ⊓ functional a b f ≤ _
    from inf_le_right.trans (iInf_le _ x))).trans (le_himp_iff.mp le_rfl)
  refine le_inf ?_ (le_iInf fun y => le_iInf fun z => le_himp_iff.mpr ?_)
  · apply (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
      (ht.trans inf_le_left)).trans
    rw [inf_iSup_eq]
    exact iSup_le fun y => le_iSup_of_le y (le_inf (inf_le_right.trans inf_le_left)
      ((inf_le_inf_left _ inf_le_right).trans (mem_congr_set le_rfl)))
  · have h := ((ht.trans inf_le_right).trans (iInf_le _ y)).trans (iInf_le _ z)
    apply (le_inf (inf_le_left.trans h) _).trans (le_himp_iff.mp le_rfl)
    exact le_inf ((le_inf (inf_le_left.trans (inf_le_left.trans
      (inf_le_left.trans inf_le_right))) (inf_le_right.trans inf_le_left)).trans
        (mem_congr_set le_rfl))
      ((le_inf (inf_le_left.trans (inf_le_left.trans
        (inf_le_left.trans inf_le_right))) (inf_le_right.trans inf_le_right)).trans
        (mem_congr_set le_rfl))

def space (a b : Name B) : Name B := cut (powers (product a b)) (functional a b)
def restrictGraph (a b f : Name B) : Name B := cut (product a b) (fun z => mem z f)

theorem mem_restrict (a b f z : Name B) :
    mem z (restrictGraph a b f) = mem z (product a b) ⊓ mem z f :=
  mem_cut _ _ (fun x y => mem_congr_item x y f)

def Maps (G : Generic M B) (a b f : Name B) : Prop :=
  ∀ x : Name B, Own M x → In G x a →
    (∃ y : Name B, Own M y ∧ In G y b ∧ In G (pair x y) f) ∧
    (∀ y : Name B, Own M y → ∀ z : Name B, Own M z →
      In G (pair x y) f ∧ In G (pair x z) f → Same G y z)

theorem truth_space (a b f : Name B) :
    Truth (mem f (space a b)) (fun _ G => SubsetIn G f (product a b) ∧ Maps G a b f) := by
  rw [space, mem_cut _ _ (functional_congr a b), mem_powers]
  exact (truth_subset _ _).and
    (Truth.all fun x => (Truth.atom (mem x a)).imp
      ((Truth.some fun y => (Truth.atom (mem y b)).and (Truth.atom (mem (pair x y) f))).and
        (Truth.all fun y => Truth.all fun z =>
          ((Truth.atom (mem (pair x y) f)).and (Truth.atom (mem (pair x z) f))).imp
            (Truth.atom (beq y z)))))

end IU1794.Extension.Internal
end

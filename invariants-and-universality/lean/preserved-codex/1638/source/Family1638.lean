import WLeast1638

/-! §16.3.8. Unordered families of table graphs, with their size tested
by the Boolean truth of an actual covering graph on a checked ordinal. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1638
open Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU.Root.Packing
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {p : B}
    {a b d μ : Cardinal.{u}} {r : ℕ}

def Wrun (r : ℕ) (a b : Cardinal.{u}) (H : (Fin r → Slot b) → Name B) (D F : Name B) : B :=
  typed (Fin r × Slot a) b F ⊓
    ⨅ x : Fin r → Slot a, ⨅ t : Fin r → Slot b,
      (⨅ i : Fin r, beq (Raw.read F (i,x i)) (checked B (t i))) ⇨ beq (Raw.read D x) (H t)

/-- A member H can be any locally typed table graph. Its name and
the witness F are chosen before testing all target cells. -/
def WfamilyCovers (r : ℕ) (a b d μ : Cardinal.{u}) (M : Name B) : B :=
  Raw.smallValue M μ ⊓ (⨅ H, mem H M ⇨ typed (Fin r → Slot b) d H) ⊓
    ⨅ D, typed (Fin r → Slot a) d D ⇨
      ⨆ H, mem H M ⊓ ⨆ F, Wrun r a b (Raw.read H) D F

def WfamilyTruth (B : Type u) [CompleteBooleanAlgebra B] (r : ℕ)
    (a b d μ : Cardinal.{u}) : B := ⨆ M, WfamilyCovers r a b d μ M

private theorem Wrun_congr {H K : (Fin r → Slot b) → Name B} {D F : Name B}
    (he : ∀ t, p ≤ beq (H t) (K t)) (h : p ≤ Wrun r a b H D F) :
    p ≤ Wrun r a b K D F := by
  refine le_inf (h.trans inf_le_left)
    (le_iInf fun x => le_iInf fun t => le_himp_iff.mpr ?_)
  have hw := le_himp_iff.mp (((h.trans inf_le_right).trans (iInf_le _ x)).trans (iInf_le _ t))
  exact (le_inf hw (inf_le_left.trans (he t))).trans (beq_trans _ _ _)

/-- Enumerate the family on the original condition and flatten all
of its tuple entries into a single checked-key graph. -/
theorem Wfamily_to_list {M : Name B} (hp : ⊥ < p) (hm : p ≤ WfamilyCovers r a b d μ M) :
    p ≤ WlistTruth B r a b d μ.ord := by
  have hc (H : Name B) : p ⊓ mem H M ≤ typed (Fin r → Slot b) d H :=
    le_himp_iff.mp (((hm.trans inf_le_left).trans inf_le_right).trans (iInf_le _ H))
  obtain ⟨e,he,hcover⟩ := Raw.enumerate hp ((hm.trans inf_le_left).trans inf_le_left)
  let g (u : Slot μ × (Fin r → Slot b)) := Raw.read (e u.1) u.2
  let L := graph g
  have eq (j : Slot μ) (t : Fin r → Slot b) :
      (⊤ : B) ≤ beq (Raw.read (e j) t) (Raw.read L (j,t)) :=
    (graph_read g (j,t)).ge.trans_eq (beq_symm _ _)
  refine le_iSup_of_le L (le_inf ?_ (le_iInf fun D => le_himp_iff.mpr ?_))
  · refine le_inf (le_top.trans (Raw.family_graph g).1.ge) (le_iInf fun k => ?_)
    have h := (le_inf le_rfl (he k.1)).trans (hc (e k.1))
    exact (le_inf (le_top.trans (eq k.1 k.2))
      ((h.trans inf_le_right).trans (iInf_le _ k.2))).trans (mem_congr_item _ _ _)
  · have hx := le_himp_iff.mp ((hm.trans inf_le_right).trans (iInf_le _ D))
    apply (le_inf (show p ⊓ typed (Fin r → Slot a) d D ≤ p from inf_le_left) hx).trans
    rw [inf_iSup_eq]
    refine iSup_le fun H => ?_
    rw [← inf_assoc,inf_iSup_eq]
    refine iSup_le fun F => ?_
    apply (inf_le_inf_right _ (le_inf le_rfl (hcover H))).trans
    rw [inf_iSup_eq,iSup_inf_eq]
    refine iSup_le fun j => le_iSup_of_le j (le_iSup_of_le F ?_)
    let q := ((p ⊓ mem H M) ⊓ beq H (e j)) ⊓ Wrun r a b (Raw.read H) D F
    have hr : q ≤ Raw.reads (Fin r → Slot b) H :=
      inf_le_left.trans (inf_le_left.trans ((hc H).trans inf_le_left))
    have hb : q ≤ beq H (e j) := inf_le_left.trans inf_le_right
    exact Wrun_congr (H := Raw.read H) (K := fun t => Raw.read L (j,t))
      (fun t => (le_inf (read_congr hb hr t) (le_top.trans (eq j t))).trans
        (beq_trans _ _ _)) inf_le_right

/-- Repetition in the list does not increase the size of its named range. -/
theorem Wlist_to_family (d₀ : Slot d) {L : Name B} (hp : ⊥ < p)
    (hl : p ≤ Wcovers (Slot μ) r a b d L) : p ≤ WfamilyTruth B r a b d μ := by
  let g (j : Slot μ) (t : Fin r → Slot b) := Raw.read L (j,t)
  let e (j : Slot μ) := graph (g j)
  let M := namedFamilyValues e
  have eq (j : Slot μ) (t : Fin r → Slot b) :
      (⊤ : B) ≤ beq (g j t) (Raw.read (e j) t) := (graph_read (g j) t).ge.trans_eq (beq_symm _ _)
  have he (j : Slot μ) : p ≤ typed (Fin r → Slot b) d (e j) := by
    refine le_inf (le_top.trans (Raw.family_graph (g j)).1.ge) (le_iInf fun t => ?_)
    exact (le_inf (le_top.trans (eq j t))
      (((hl.trans inf_le_left).trans inf_le_right).trans (iInf_le _ (j,t)))).trans
      (mem_congr_item _ _ _)
  have hc (D : Name B) := le_himp_iff.mp ((hl.trans inf_le_right).trans (iInf_le _ D))
  let A : Named B r a (Slot d) := fun _ => pureColor B d₀
  obtain ⟨j₀,_⟩ := positivePiece hp
    ((le_inf le_rfl (le_top.trans (asGraph_typed A).ge)).trans (hc (asGraph A)))
  refine le_iSup_of_le M (le_inf (le_inf (le_top.trans (range_small e j₀).ge)
    (le_iInf fun H => le_himp_iff.mpr ?_)) (le_iInf fun D => le_himp_iff.mpr ?_))
  · unfold M
    rw [range_mem,inf_iSup_eq]
    refine iSup_le fun j => ?_
    have h : p ⊓ beq H (e j) ≤ beq (e j) H := inf_le_right.trans_eq (beq_symm _ _)
    have ht : p ⊓ beq H (e j) ≤ typed (Fin r → Slot b) d (e j) := inf_le_left.trans (he j)
    have hr := ht.trans inf_le_left
    exact le_inf (reads_congr h hr) (le_iInf fun t =>
      (le_inf (read_congr h hr t) ((ht.trans inf_le_right).trans (iInf_le _ t))).trans
        (mem_congr_item _ _ _))
  · refine (hc D).trans (iSup_le fun j => iSup_le fun F =>
      le_iSup_of_le (e j) (le_inf ?_ (le_iSup_of_le F ?_)))
    · unfold M
      rw [range_mem]
      exact le_iSup_of_le j (le_top.trans (beq_refl _).ge)
    · exact Wrun_congr (H := g j) (K := Raw.read (e j)) (fun t => le_top.trans (eq j t)) le_rfl

theorem Wfamily_eq_list (d₀ : Slot d) :
    WfamilyTruth B r a b d μ = WlistTruth B r a b d μ.ord := by
  apply le_antisymm
  · refine iSup_le fun M => ?_
    by_cases h : WfamilyCovers r a b d μ M ≤ ⊥
    · exact h.trans bot_le
    exact Wfamily_to_list (lt_of_le_not_ge bot_le h) le_rfl
  · refine iSup_le fun L => ?_
    by_cases h : Wcovers (Slot μ) r a b d L ≤ ⊥
    · exact h.trans bot_le
    exact Wlist_to_family d₀ (lt_of_le_not_ge bot_le h) le_rfl

theorem family_iff_Budget (b₀ : Slot b) (d₀ : Slot d) :
    p ≤ WfamilyTruth B r a b d μ ↔ Budget p r a b (Slot d) μ := by
  rw [Wfamily_eq_list d₀, ← budget_iff_WlistTruth b₀ d₀, card_ord]

theorem WU_eq_family (b₀ : Slot b) (d₀ : Slot d) :
    WU p r a b d = sInf {μ | p ≤ WfamilyTruth B r a b d μ} :=
  congrArg sInf (Set.ext fun _ =>
    (budget_iff_WBudget b₀ d₀).symm.trans (family_iff_Budget b₀ d₀).symm)

end IU1638
end

#print axioms IU1638.Wfamily_to_list
#print axioms IU1638.Wlist_to_family
#print axioms IU1638.Wfamily_eq_list
#print axioms IU1638.family_iff_Budget
#print axioms IU1638.WU_eq_family

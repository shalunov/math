import ReadBorel1634

/-! §16.3.4(b), the Cohen ending after the graph iteration.
A single name for a binary target on κ × ω₁ defeats every named Borel
test and even arbitrary names for the two labellings. We use the same
Add(ω,κ), regular-open completion and real-valued square semantics as
for the positive abstract decoder. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal IU1631 IU1637Cohen EastonGround Set Order
universe u
variable {κ : Cardinal.{u}}

abbrev Probe := Color (succ (ℵ₀ : Cardinal.{u}))

/-- Use a different Cohen coordinate for every target cell. -/
def cells (κ : Cardinal.{u}) (hk : succ ℵ₀ < κ) : (Color κ × Probe.{u}) ↪ Coord κ :=
  Classical.choice ((Cardinal.le_def _ _).mp (by
    have h := (le_succ ℵ₀).trans hk.le
    simp only [Probe,Coord,Color,mk_prod,lift_id,mk_ord_toType]
    rw [mul_eq_left h hk.le (aleph0_pos.trans_le (le_succ ℵ₀)).ne',
      mul_eq_left h h aleph0_pos.ne']))

def target (e : (Color κ × Probe.{u}) ↪ Coord κ) (i : Color κ) (j : Probe.{u}) : RO κ :=
  bit ℵ₀ (e (i,j))

theorem fresh_row (hk : succ ℵ₀ < κ) (e : (Color κ × Probe.{u}) ↪ Coord κ)
    (S : Set (Coord κ)) (hS : #S ≤ succ ℵ₀) :
    ∃ i : Color κ, ∀ j : Probe.{u}, e (i,j) ∉ S := by
  by_contra! hn
  choose j hj using hn
  let k : Color κ → S := fun i => ⟨e (i,j i), hj i⟩
  have hi : Function.Injective k := fun _ _ h =>
    (Prod.mk.inj (e.injective (congrArg Subtype.val h))).1
  exact hk.not_ge ((mk_ord_toType κ).symm.trans_le ((mk_le_of_injective hi).trans hS))

theorem fresh_probe (e : (Color κ × Probe.{u}) ↪ Coord κ)
    (i : Color κ) (S : Set (Coord κ)) (hS : S.Countable) :
    ∃ j : Probe.{u}, e (i,j) ∉ S := by
  by_contra! hn
  let k : Probe.{u} → S := fun j => ⟨e (i,j), hn j⟩
  have hi : Function.Injective k := fun _ _ h =>
    (Prod.mk.inj (e.injective (congrArg Subtype.val h))).2
  exact (lt_succ ℵ₀).not_ge ((mk_ord_toType _).symm.trans_le
    ((mk_le_of_injective hi).trans (le_aleph0_iff_set_countable.mpr hS)))

/-- Every code parameter and every probe label together depend on only
ω₁ coordinates. After the row is fixed its label uses just countably
many further coordinates. A remaining bit cannot be predicted locally. -/
theorem no_read_rectangle (hk : succ ℵ₀ < κ) (e : (Color κ × Probe.{u}) ↪ Coord κ)
    (c : Code (RO κ)) (v : Values (RO κ)) (T : Test (RO κ))
    (f : Color κ → RealName (RO κ)) (g : Probe.{u} → RealName (RO κ)) :
    c.reads v T ⊓ (⨅ i, ⨅ j, same (T (f i) (g j)) (target e i j)) = ⊥ := by
  apply bot_unique
  intro p hp
  have h := (condition_le_iff _ _).mpr hp
  obtain ⟨A,hA,ha⟩ := support_code c
  obtain ⟨D,hD,hd⟩ := support_bit (condition p)
  choose E hE he using (fun j => support_family (g j))
  let S := (A ∪ D) ∪ ⋃ j, E j
  have hS : #S ≤ succ ℵ₀ := by
    refine (mk_union_le _ _).trans ((add_le_add ?_ ?_).trans_eq (add_eq_self (le_succ ℵ₀)))
    · exact (le_aleph0_iff_set_countable.mpr (hA.union hD)).trans (le_succ _)
    · apply lt_succ_iff.mp
      apply (card_iUnion_lt_iff_forall_of_isRegular (isRegular_succ (le_succ ℵ₀))
        ((mk_ord_toType _).trans_lt (lt_succ _))).mpr
      exact fun j => (le_aleph0_iff_set_countable.mpr (hE j)).trans_lt
        ((lt_succ ℵ₀).trans (lt_succ _))
  obtain ⟨i,hi⟩ := fresh_row hk e S hS
  obtain ⟨U,hU,hu⟩ := support_family (f i)
  obtain ⟨j,hj⟩ := fresh_probe e i (U ∪ dom p)
    (hU.union (le_aleph0_iff_set_countable.mp p.small.le))
  have hc : Kept (S ∪ U) c :=
    ha.mono (fun _ hx => Or.inl (Or.inl (Or.inl hx)))
  have hcond : Supported (S ∪ U) (condition p) :=
    hd.mono (fun _ hx => Or.inl (Or.inl (Or.inr hx)))
  have hs := code_read (x := f i) (y := g j) hc
    (fun n => (hu n).mono subset_union_right)
    (fun n => (he j n).mono (fun _ hx => Or.inl (Or.inr (mem_iUnion.mpr ⟨j,hx⟩))))
    hcond (h.trans inf_le_left)
  have heq := (((h.trans inf_le_right).trans (iInf_le _ i)).trans (iInf_le _ j))
  have hv : condition p ≤ same (condition p ⊓ T (f i) (g j)) (target e i j) := by
    apply le_inf
    · rw [le_himp_iff]
      exact inf_le_right.trans (le_himp_iff.mp (heq.trans inf_le_left))
    · rw [le_himp_iff]
      exact le_inf inf_le_left (le_himp_iff.mp (heq.trans inf_le_right))
  exact (no_local_read hs p (e (i,j))
    (fun hx => hx.elim (hi j) (fun ht => hj (Or.inl ht)))
    (fun ht => hj (Or.inr ht)) hv).elim

def rectangle (e : (Color κ × Probe.{u}) ↪ Coord κ) (T : Test (RO κ)) : RO κ :=
  ⨆ f : Color κ → RealName (RO κ), ⨆ g : Probe.{u} → RealName (RO κ),
    ⨅ i, ⨅ j, same (T (f i) (g j)) (target e i j)

theorem noBorelRectangle (hk : succ ℵ₀ < κ) (e : (Color κ × Probe.{u}) ↪ Coord κ)
    (T : Test (RO κ)) : bitTest T ⊓ rectangle e T = ⊥ := by
  apply bot_unique
  unfold bitTest rectangle
  rw [iSup_inf_eq]
  refine iSup_le fun c => ?_
  rw [iSup_inf_eq]
  refine iSup_le fun v => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun f => ?_
  rw [inf_iSup_eq]
  exact iSup_le fun g => (no_read_rectangle hk e c v T f g).le

theorem binary_to_rectangle (hk : succ ℵ₀ < κ) (e : (Color κ × Probe.{u}) ↪ Coord κ)
    (T : Test (RO κ)) : binaryCovers κ T ≤ rectangle e T := by
  have hi : #Probe.{u} ≤ #(Color κ) :=
    (mk_ord_toType _).trans_le (hk.le.trans_eq (mk_ord_toType κ).symm)
  obtain ⟨d⟩ := (Cardinal.le_def _ _).mp hi
  have : Nonempty Probe.{u} := colorNonempty (le_succ ℵ₀)
  let a (i k : Color κ) := target e i (Function.invFun d k)
  refine (iInf_le _ a).trans ?_
  refine iSup_le fun f => iSup_le fun g => le_iSup_of_le f
    (le_iSup_of_le (g ∘ d) (le_iInf fun i => le_iInf fun j => ?_))
  simpa only [a, Function.leftInverse_invFun d.injective j, Function.comp_apply] using
    ((iInf_le _ i).trans (iInf_le _ (d j)) :
      (⨅ l, ⨅ k, same (T (f l) (g k)) (a l k)) ≤ same (T (f i) (g (d j))) (a i (d j)))

theorem noBinaryBorel (κ : Cardinal.{u}) (hk : succ ℵ₀ < κ) :
    binaryBorelTruth κ (RO κ) = ⊥ := by
  apply bot_unique
  refine iSup_le fun T => ?_
  exact (inf_le_inf_left _ (binary_to_rectangle hk (cells κ hk) T)).trans
    (noBorelRectangle hk _ T).le

theorem covers_to_binary {B : Type u} [CompleteBooleanAlgebra B] (F : Decoder B) (n : ℕ) :
    covers κ F ≤ binaryCovers κ (fun x y => F x y n) := by
  refine le_iInf fun a => (iInf_le _ (fun i j _ => a i j)).trans ?_
  refine iSup_le fun f => iSup_le fun g => le_iSup_of_le f (le_iSup_of_le g ?_)
  exact le_iInf fun i => le_iInf fun j =>
    ((iInf_le _ i).trans (iInf_le _ j)).trans (iInf_le _ n)

theorem noBorel (κ : Cardinal.{u}) (hk : succ ℵ₀ < κ) : borelTruth κ (RO κ) = ⊥ := by
  apply bot_unique
  refine le_trans ?_ (noBinaryBorel κ hk).le
  refine iSup_le fun F => le_iSup_of_le (fun x y => F x y 0) ?_
  exact inf_le_inf (iInf_le _ 0) (inf_le_right.trans (covers_to_binary F 0))

end IU1634.Borel
#print axioms IU1634.Borel.noBorelRectangle
#print axioms IU1634.Borel.noBinaryBorel
#print axioms IU1634.Borel.noBorel

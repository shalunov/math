import MBV.FixedFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

/-- Too few partial single-valued rows cannot cover an infinite palette
on a positive Boolean piece. Restrict to a regular subroster larger
than the row set and apply the protected cofinality bound. -/
theorem small_rows {P T W : Type u} [Preorder P] (hp : RegularProtection P)
    (hi : ℵ₀ ≤ #W) (ht : #T < #W) (F : T → W → PosetRO P)
    (hd : ∀ i x y, x ≠ y → Disjoint (F i x) (F i y)) :
    (⨅ x, ⨆ i, F i x) = ⊥ := by
  have reg : ∃ ψ : Cardinal.{u}, ψ.IsRegular ∧ #T < ψ ∧ ψ ≤ #W := by
    rcases lt_or_ge (#T) ℵ₀ with h|h
    · exact ⟨ℵ₀,isRegular_aleph0,h,hi⟩
    · exact ⟨succ #T,isRegular_succ h,lt_succ _,succ_le_of_lt ht⟩
  obtain ⟨ψ,hψ,hT,hW⟩ := reg
  let V := DeltaCount.Stage ψ
  obtain ⟨e⟩ := (Cardinal.le_def V W).mp ((mk_ord_toType _).trans_le hW)
  have : Nonempty V := stage_nonempty_of_regular hψ
  have : NoMaxOrder V := (noTopOrder_iff_noMaxOrder V).mp (Order.one_lt_cof_iff.mp
    ((one_lt_aleph0.trans_le hψ.aleph0_le).trans_eq (DeltaCount.stage_cof hψ).symm))
  let G (i : T) (v : V) := F i (e v)
  have hG (i : T) (v w : V) (ne : v ≠ w) : Disjoint (G i v) (G i w) :=
    hd i _ _ (e.injective.ne ne)
  apply bot_unique
  refine le_trans ?_ ((hp hψ hT).partialMatrix le_rfl (Classical.arbitrary V) G hG).le
  apply le_iInf
  intro b
  obtain ⟨v,hv⟩ := exists_gt b
  refine le_trans (iInf_le _ (e v)) ?_
  apply iSup_mono
  exact fun i => le_iSup (fun w : Ioi b => G i w.val) ⟨v,hv⟩

/-- Pull back the cofinal levels of the singular scale along an
injection of the proposed roots into the checked roster. -/
theorem grouped_roots {R : Type u} {ρ : Cardinal.{u}} (hr : ρ.IsSingular) (h : #R ≤ ρ) :
    ∃ group : Index ρ → Set R, (∀ i, #(group i) < ρ) ∧ ∀ r, ∃ i, r ∈ group i := by
  obtain ⟨l⟩ := levels_exist hr
  obtain ⟨e⟩ := (Cardinal.le_def R (DeltaCount.Stage ρ)).mp (h.trans_eq (mk_ord_toType _).symm)
  let group (i : Index ρ) := {r | l.rank (e r) ≤ i}
  refine ⟨group,?_,fun r => ⟨l.rank (e r),le_refl (l.rank (e r))⟩⟩
  intro i
  let f (r : group i) : {x // l.rank x ≤ i} := ⟨e r.val,r.property⟩
  have inj : Function.Injective f :=
    fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he))
  exact (mk_le_of_injective inj).trans_lt (l.small i)

#print axioms small_rows
#print axioms grouped_roots
end MixedBV
end

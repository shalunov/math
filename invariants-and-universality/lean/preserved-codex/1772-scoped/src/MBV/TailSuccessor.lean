import MBV.TailFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {P X : Type u} [Preorder P] {r b : Cardinal.{u}}
local notation "B" => PosetRO P

/-- Small ambient sets admit the single menu consisting of the whole set. -/
theorem bank_whole (hb : ℵ₀ ≤ b) (hx : #X ≤ r) : MenuBank P X r b := by
  obtain ⟨e⟩ := (Cardinal.le_def X (DeltaCount.Stage r)).mp (hx.trans_eq (mk_ord_toType _).symm)
  refine ⟨fun _ _ => ⊤,?_,?_⟩
  · intro _
    refine ⟨fun i x => if e x = i then ⊤ else ⊥,?_,?_⟩
    · intro i x y ne
      dsimp only
      split_ifs with h h'
      · exact (ne (e.injective (h.trans h'.symm))).elim
      · exact disjoint_bot_right
      · exact disjoint_bot_left
      · exact disjoint_bot_left
    · intro x
      exact top_unique (le_iSup_of_le (e x) (by simp))
  · intro D _
    obtain ⟨i⟩ := Cardinal.mk_ne_zero_iff.mp
      ((mk_ord_toType b).trans_ne (aleph0_pos.trans_le hb).ne')
    exact top_unique (le_iSup_of_le i (le_iInf fun _ => le_himp_iff.mpr le_top))

def extendMenu {S : Set X} (M : S → B) (x : X) : B :=
  if h : x ∈ S then M ⟨x,h⟩ else ⊥

theorem short_extend {S : Set X} {M : S → B} (h : ShortMenu r M) :
    ShortMenu r (extendMenu M) := by
  obtain ⟨f,hs,hf⟩ := h
  refine ⟨fun i => extendMenu (f i),?_,?_⟩
  · intro i x y ne
    dsimp only [extendMenu]
    split_ifs
    · exact hs i _ _ (fun e => ne (congrArg Subtype.val e))
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  · intro y
    by_cases hy : y ∈ S
    · simpa only [extendMenu,dite_eq_left hy] using hf ⟨y,hy⟩
    simp [extendMenu,hy]

/-- A short request at a regular rank lies in a proper initial segment.
The bound is allowed to vary with the Boolean piece. -/
theorem short_bounded {a : Cardinal.{u}} (ha : a.IsRegular) (hr : r < a)
    (hp : RegularProtection P) (e : X ≃ DeltaCount.Stage a)
    {D : X → B} (hD : ShortMenu r D) :
    (⨆ u : DeltaCount.Stage a, ⨅ x : {x // u ≤ e x}, (D x.val)ᶜ) = ⊤ := by
  obtain ⟨f,hs,hf⟩ := hD
  let F (j : DeltaCount.Stage r) (y : DeltaCount.Stage a) := f j (e.symm y)
  have hd (j : DeltaCount.Stage r) (y z : DeltaCount.Stage a) (ne : y ≠ z) :
      Disjoint (F j y) (F j z) := hs j _ _ (e.symm.injective.ne ne)
  have h0 := (hp ha hr).partialMatrix (mk_ord_toType r).le
    (Classical.choice (stage_nonempty_of_regular ha)) F hd
  have cover : (⨆ v : DeltaCount.Stage a, (⨆ j, ⨆ y : Ioi v, F j y.val)ᶜ) = ⊤ := by
    unfold CofEvent at h0
    rw [← compl_iInf,h0,compl_bot]
  have : Nonempty (DeltaCount.Stage a) := stage_nonempty_of_regular ha
  have : NoMaxOrder (DeltaCount.Stage a) :=
    (noTopOrder_iff_noMaxOrder _).mp (Order.one_lt_cof_iff.mp
      ((one_lt_aleph0.trans_le ha.aleph0_le).trans_eq (DeltaCount.stage_cof ha).symm))
  apply top_unique
  apply cover.ge.trans
  apply iSup_le
  intro v
  obtain ⟨u,hu⟩ := exists_gt v
  apply le_iSup_of_le u
  apply le_iInf
  intro x
  apply compl_le_compl
  rw [← hf]
  apply iSup_mono
  intro j
  apply le_iSup_of_le (⟨e x.val,hu.trans_le x.property⟩ : Ioi v)
  simp only [F,Equiv.symm_apply_apply,le_refl]

theorem bank_regular (hp : RegularProtection P) {a : Cardinal.{u}}
    (ha : a.IsRegular) (hr : r < a) (hb : a ≤ b) (hx : #X = a)
    (small : ∀ S : Set X, #S < a → MenuBank P S r b) : MenuBank P X r b := by
  obtain ⟨e⟩ := (Cardinal.eq (α := X) (β := DeltaCount.Stage a)).mp
    (hx.trans (mk_ord_toType _).symm)
  let S (u : DeltaCount.Stage a) := {x : X | e x < u}
  have hS (u : DeltaCount.Stage a) : #(S u) < a := by
    let f (x : S u) : Iio u := ⟨e x.val,x.property⟩
    have inj : Function.Injective f :=
      fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
    exact (mk_le_of_injective inj).trans_lt (DeltaCount.stage_initial_small u)
  choose M hM cov using fun u => small (S u) (hS u)
  let J := DeltaCount.Stage a × DeltaCount.Stage b
  have size : #J = #(DeltaCount.Stage b) := by
    unfold J
    simp only [mk_prod,Cardinal.lift_id,show #(DeltaCount.Stage a) = a from mk_ord_toType _,
      show #(DeltaCount.Stage b) = b from mk_ord_toType _]
    exact (mul_eq_max ha.aleph0_le (ha.aleph0_le.trans hb)).trans (max_eq_right hb)
  obtain ⟨enc⟩ := Cardinal.eq.mp size
  refine ⟨fun j => extendMenu (M (enc.symm j).1 (enc.symm j).2),
    fun j => short_extend (hM _ _),?_⟩
  intro D hD
  apply top_unique
  apply (short_bounded ha hr hp e hD).ge.trans
  apply iSup_le
  intro u
  have shr : ShortMenu r (fun x : S u => D x.val) := by
    obtain ⟨f,hs,hf⟩ := hD
    exact ⟨fun i x => f i x.val,fun i x y ne => hs _ _ _ (fun h => ne (Subtype.ext h)),
      fun x => hf x.val⟩
  apply (le_inf le_rfl (le_top.trans (cov u _ shr).ge)).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro j
  apply le_iSup_of_le (enc (u,j))
  dsimp only
  rw [Equiv.symm_apply_apply]
  apply le_iInf
  intro x
  by_cases h : x ∈ S u
  · simpa only [extendMenu,dite_eq_left h] using
      (inf_le_right.trans (iInf_le (fun y : S u => D y.val ⇨ M u j y) ⟨x,h⟩) :
        (⨅ y : {y // u ≤ e y}, (D y.val)ᶜ) ⊓ (⨅ y : S u, D y.val ⇨ M u j y) ≤ _)
  · apply le_himp_iff.mpr
    have hd : (⨅ y : {y // u ≤ e y}, (D y.val)ᶜ) ≤ (D x)ᶜ :=
      iInf_le (fun y : {y // u ≤ e y} => (D y.val)ᶜ) ⟨x,le_of_not_gt h⟩
    exact ((inf_le_inf (inf_le_left.trans hd) le_rfl).trans
      (disjoint_iff_inf_le.mp (le_compl_iff_disjoint_right.mp le_rfl))).trans bot_le

#print axioms bank_whole
#print axioms short_bounded
#print axioms bank_regular
end MixedBV
end

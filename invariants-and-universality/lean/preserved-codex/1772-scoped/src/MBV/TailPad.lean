import MBV.TailSuccessor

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
variable {P : Type u} [Preorder P] {r b : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage b
local notation "T" => DeltaCount.Stage r

/-- Fill the vacant positions of a short menu by fresh entries above its bound
on each Boolean piece. The resulting injection has range containing the menu. -/
theorem menu_injection (hp : RegularProtection P) (hb : b.IsRegular) (hr : r < b)
    {D : V → B} (hd : ShortMenu r D) :
    ∃ f : T → V → B, Functional f ∧
      (∀ i j y, i ≠ j → Disjoint (f i y) (f j y)) ∧ ∀ y, D y ≤ ⨆ i, f i y := by
  have large (u : V) : b ≤ #(Ici u) := by
    by_contra! h
    have hlt := (mk_union_le (Iio u) (Ici u)).trans_lt
      (Cardinal.add_lt_of_lt hb.aleph0_le (DeltaCount.stage_initial_small u) h)
    have hall : Iio u ∪ Ici u = (univ : Set V) := by
      ext x
      exact ⟨fun _ => mem_univ _,fun _ => lt_or_ge x u⟩
    rw [hall,mk_univ,show #V = b from mk_ord_toType _] at hlt
    exact (lt_irrefl _) hlt
  have embeds (u : V) : Nonempty (T ↪ Ici u) :=
    (Cardinal.le_def T (Ici u)).mp ((mk_ord_toType _).trans_le (hr.le.trans (large u)))
  let e (u : V) : T ↪ Ici u := Classical.choice (embeds u)
  let A (u : V) := ⨅ x : Ici u, (D x.val)ᶜ
  have bound : (⨆ u, A u) = ⊤ := short_bounded hb hr hp (Equiv.refl V) hd
  obtain ⟨part,ht,hle,hdis⟩ := arbitrary_cover_partition A bound
  let pad (i : T) (y : V) := ⨆ u : {u : V // (e u i).val = y}, part u.val
  have total (i : T) : (⨆ y, pad i y) = ⊤ := by
    apply top_unique
    apply ht.ge.trans
    apply iSup_le
    intro u
    exact le_iSup_of_le (e u i).val
      (le_iSup_of_le (⟨u,rfl⟩ : {w : V // (e w i).val = (e u i).val}) le_rfl)
  have fresh (i : T) (y : V) : pad i y ≤ (D y)ᶜ := by
    apply iSup_le
    rintro ⟨u,rfl⟩
    exact (hle u).trans (iInf_le (fun x : Ici u => (D x.val)ᶜ) (e u i))
  have sep (i j : T) (y z : V)
      (ne : ∀ u, (e u i).val = y → (e u j).val = z → False) :
      Disjoint (pad i y) (pad j z) := by
    apply disjoint_iff_inf_le.mpr
    unfold pad
    rw [iSup_inf_eq]
    refine iSup_le fun u => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun v => ?_
    apply disjoint_iff_inf_le.mp
    apply hdis
    intro huv
    exact ne u.val u.property (by rw [huv]; exact v.property)
  have degree : upperDegree D T = ⊤ := by
    obtain ⟨m,hs,hc⟩ := hd
    exact top_unique (le_iSup (fun a : LocalList D T => a.piece)
      ⟨⊤,m,hs,fun y => inf_le_right.trans_eq (hc y).symm⟩)
  let a := ports D T
  have list (y : V) : (⨆ i, a.atSlot i y) = D y := by rw [a.exactList,degree,top_inf_eq]
  let used (i : T) := ⨆ y, a.atSlot i y
  let f (i : T) (y : V) := a.atSlot i y ⊔ ((used i)ᶜ ⊓ pad i y)
  have cross (i j : T) (y : V) : Disjoint ((used i)ᶜ ⊓ pad i y) (a.atSlot j y) :=
     (le_compl_iff_disjoint_right.mp (fresh i y)).mono inf_le_right
       ((le_iSup (fun k => a.atSlot k y) j).trans_eq (list y))
  have alt (i : T) (y z : V) : Disjoint ((used i)ᶜ ⊓ pad i y) (a.atSlot i z) :=
     (disjoint_compl_left : Disjoint (used i)ᶜ (used i)).mono inf_le_left (le_iSup (a.atSlot i) z)
  refine ⟨f,⟨?_,?_⟩,?_,?_⟩
  · intro i
    apply top_unique
    rw [← (sup_compl_eq_top : used i ⊔ (used i)ᶜ = ⊤)]
    apply sup_le
    · exact iSup_mono (fun y => le_sup_left)
    · rw [← inf_top_eq ((used i)ᶜ),← total i,inf_iSup_eq]
      exact iSup_mono (fun y => le_sup_right)
  · intro i y z ne
    have dis := sep i i y z (fun _ h k => ne (h.symm.trans k))
    exact disjoint_sup_left.mpr ⟨disjoint_sup_right.mpr ⟨a.single i y z ne,(alt i z y).symm⟩,
      disjoint_sup_right.mpr ⟨alt i y z,dis.mono inf_le_right inf_le_right⟩⟩
  · intro i j y ne
    have dis := sep i j y y (fun u h k => ne ((e u).injective (Subtype.ext (h.trans k.symm))))
    exact disjoint_sup_left.mpr ⟨disjoint_sup_right.mpr ⟨a.once y i j ne,(cross j i y).symm⟩,
      disjoint_sup_right.mpr ⟨cross i j y,dis.mono inf_le_right inf_le_right⟩⟩
  · intro y
    exact (list y).ge.trans (iSup_mono fun i => le_sup_left)

#check menu_injection
#print axioms menu_injection
end MixedBV
end

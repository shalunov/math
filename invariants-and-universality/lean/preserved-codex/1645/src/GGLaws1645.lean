import GGName1645

/-! Laws of the Boolean group. The ground test is evaluated separately
on each finite selection of labels. A derived element is reduced to a
finite product only on a piece witnessing that product. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.GG.Model
open Cardinal IU1631 IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {a : Cardinal.{u}} {L : Law}
variable {g : Model B a L} {U : Ultra B} {x y : Val B a} {u v : g.T.X} {p : B}

theorem At.power (hx : g.At U x u) (n : ℕ) :
    g.At U (g.group.power x n) (GTPow (g.T.mul (g.σ U)) g.T.one u n) := by
  induction n with
  | zero => exact g.unit_at U
  | succ _ ih => exact ih.mul hx

theorem At.comm (hx : g.At U x u) (hy : g.At U y v) :
    ∃ c ∈ g.T.center, g.At U (g.group.comm x y) c :=
  ⟨_,g.T.comm (g.σ U) u v,((hx.mul hy).mul hx.inv).mul hy.inv⟩

variable (g)

theorem laws (p : B) : g.group.Laws p where
  ext := fun _ _ _ _ hx he => g.check1 hx fun U _ ht tx =>
    (tx.congr (U.up he ht)).mem
  unit_mem := g.pure_mem p _
  inv_mem := fun _ _ _ hx => g.check1 hx fun _ _ _ tx => tx.inv.mem
  mul_mem := fun _ _ _ _ hx hy => g.check2 hx hy fun _ _ _ _ tx ty => (tx.mul ty).mem
  inv_congr := fun _ _ _ _ hx he => g.check1 hx fun U _ ht tx =>
    tx.inv.same (tx.congr (U.up he ht)).inv
  mul_congr := fun _ _ _ _ _ _ hx hy h₁ h₂ => g.check2 hx hy fun U _ _ ht tx ty =>
    (tx.mul ty).same ((tx.congr (U.up h₁ ht)).mul (ty.congr (U.up h₂ ht)))
  assoc := fun _ _ _ _ _ hx hy hz => g.check3 hx hy hz fun _ u v w _ tx ty tz =>
    (((tx.mul ty).mul tz).iff (tx.mul (ty.mul tz))).mpr (g.T.assoc _ u v w)
  left := fun _ _ _ hx => g.check1 hx fun U u _ tx =>
    (((g.unit_at U).mul tx).iff tx).mpr (g.T.left _ u)
  right := fun _ _ _ hx => g.check1 hx fun U u _ tx =>
    ((tx.mul (g.unit_at U)).iff tx).mpr (g.T.right _ u)
  inverse := fun _ _ _ hx => g.check1 hx fun U u _ tx =>
    ((tx.inv.mul tx).iff (g.unit_at U)).mpr (g.T.inverse _ u)

theorem classTwo (p : B) : g.group.classTwo p := by
  intro q _ x y z hx hy hz
  refine g.check3 hx hy hz fun U u v w _ tx ty tz => ?_
  obtain ⟨c,hc,tc⟩ := tx.comm ty
  exact ((tc.mul tz).iff (tz.mul tc)).mpr (g.T.central _ _ _ hc)

theorem exponent (p : B) {n : ℕ}
    (h : ∀ τ z, GTPow (g.T.mul τ) g.T.one z n = g.T.one) : g.group.exponent p n :=
  fun _ _ _ hx => g.check1 hx fun U u _ tx =>
    ((tx.power n).iff (g.unit_at U)).mpr (h _ u)

theorem comm_center (hx : g.group.has p x) (hy : g.group.has p y) :
    p ≤ g.central (g.group.comm x y) := by
  refine g.check2 hx hy fun _ _ _ _ tx ty => ?_
  obtain ⟨c,hc,tc⟩ := tx.comm ty
  exact tc.cent hc

theorem word_center (l : List (Val B a × Val B a))
    (hl : ∀ z ∈ l, g.group.has p z.1 ∧ g.group.has p z.2) :
    p ≤ g.central (g.group.word l) := by
  induction l with
  | nil => exact check fun U _ => (g.unit_at U).cent g.T.one_mem
  | cons z l ih =>
    obtain ⟨hx,hy⟩ := hl z List.mem_cons_self
    have h := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))
    exact g.checkCent₂ (g.comm_center hx hy) h fun _ _ _ hu hv tu tv =>
      (tu.mul tv).cent (g.T.closed _ _ _ hu hv)

theorem derived_center (hx : g.group.derived p x) : p ≤ g.central x := by
  by_contra hn
  have ht : ⊥ < p ⊓ (g.central x)ᶜ := bot_lt_iff_ne_bot.mpr (fun e =>
    hn (disjoint_compl_right_iff.mp (disjoint_iff.mpr e)))
  obtain ⟨s,hs,hs',l,hl,he⟩ := hx.2 _ inf_le_left ht
  have hm : s ≤ g.central x :=
    g.checkCent (g.word_center l hl) fun U _ hu hU tw =>
      (tw.congr (U.up (he.trans_eq (Index.agree_symm _ _)) hU)).cent hu
  exact hs'.not_ge ((le_inf hm (hs.trans inf_le_right)).trans inf_compl_eq_bot.le)

theorem derivedExponent (p : B) {n : ℕ}
    (h : ∀ τ z, z ∈ g.T.center → GTPow (g.T.mul τ) g.T.one z n = g.T.one) :
    g.group.derivedExponent p n :=
  fun _ _ _ hx => g.checkCent (g.derived_center hx) fun U u hu _ tx =>
    ((tx.power n).iff (g.unit_at U)).mpr (h _ u hu)

theorem smallDerived (p : B) (h : ∀ i j, i ∈ g.T.center → j ∈ g.T.center →
    i = g.T.one ∨ j = g.T.one ∨ i = j) : g.group.smallDerived p := by
  intro q _ x y hx hy
  refine g.checkCent₂ (g.derived_center hx) (g.derived_center hy) fun U u v hu hv tx ty => ?_
  rcases h u v hu hv with h|h|h
  · exact U.up (le_sup_left.trans le_sup_left) ((tx.iff (g.unit_at U)).mpr h)
  · exact U.up (le_sup_right.trans le_sup_left) ((ty.iff (g.unit_at U)).mpr h)
  · exact U.up le_sup_right ((tx.iff ty).mpr h)

theorem holds (p : B) : L.holds p g.group := by
  refine ⟨g.laws p,?_⟩
  cases L with
  | two => exact g.classTwo p
  | exponent e h => exact ⟨g.classTwo p,g.exponent p (g.T.exponent e h rfl)⟩
  | derived n h => exact ⟨g.classTwo p,g.derivedExponent p (g.T.derived n h rfl)⟩
  | small b =>
    refine ⟨g.smallDerived p (g.T.small b rfl),fun hb => ?_⟩
    subst b
    exact g.exponent p (g.T.four rfl)

end IU1645.GG.Model
end

#print axioms IU1645.GG.Model.laws
#print axioms IU1645.GG.Model.derived_center
#print axioms IU1645.GG.Model.holds

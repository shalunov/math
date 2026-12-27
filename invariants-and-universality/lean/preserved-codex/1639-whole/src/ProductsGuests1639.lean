import BranchCount1639

/-! Padding a section by the identity gives one fixed group of host
sections, even when the chosen embedding has smaller support. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {B : Type} [CompleteBooleanAlgebra B] {p q r : B} {κ μ : Cardinal.{0}}
variable {C : Type} [CommGroup C] {G H : Type} [Group G] [Group H]
    {m n : ℕ}

def subfiber (X : Fiber K B) (h : q ≤ X.p) : Fiber K B :=
  ⟨X.A,q,h.trans X.valid,X.inhabited⟩

theorem pad (X : Fiber K B) (h : q ≤ X.p) :
    ∃ f : (subfiber X h).Point →* X.Point, ∀ x y, ∀ r ≤ q,
      r ≤ X.congruence.eq (f x) (f y) ↔ r ≤ (subfiber X h).congruence.eq x y := by
  let L := subfiber X h
  let V (x : L.Point) (i) := x.val i ⊔ qᶜ ⊓ (1 : X.Point).val i
  have hv (x : L.Point) : X.p ≤ ⨆ i, V x i := by
    rw [← sup_inf_inf_compl (x := X.p) (y := q)]
    refine sup_le ((inf_le_right.trans x.cover).trans (iSup_mono fun _ => le_sup_left))
      ((1 : X.Point).decide inf_le_left fun i _ hs hi =>
        le_iSup_of_le i (le_sup_of_le_right (le_inf (hs.trans inf_le_right) hi)))
  choose f hf using fun x => X.select (V x) (hv x) (fun i =>
    inf_le_right.trans (sup_le (x.typed i) (inf_le_right.trans ((1 : X.Point).typed _))))
  have act (x : L.Point) (i) : q ⊓ (f x).val i ≤ x.val i := by
    refine (inf_le_inf_left _ (hf x i)).trans ?_
    unfold V
    rw [inf_sup_left,← inf_assoc,inf_compl_eq_bot,bot_inf_eq,sup_bot_eq]
    exact inf_le_right
  have off (x : L.Point) : qᶜ ≤ X.congruence.eq (f x) 1 := by
    refine le_iInf fun i => over fun r hr hi => ?_
    have hw := le_inf hr (hi.trans (hf x i))
    unfold V at hw
    rw [inf_sup_left,← inf_assoc,inf_idem] at hw
    exact hw.trans (sup_le (((inf_le_inf_left _ (x.small i)).trans_eq compl_inf_eq_bot).trans
      bot_le) inf_le_right)
  have hm (x y : L.Point) : f (x*y) = f x * f y := by
    apply (X.eq_iff _ _).mp
    apply Middle.merge (a := q)
    · refine le_iInf fun i => over fun s hs hi => ?_
      refine (f x).decide (hs.trans h) fun j _ hj hx =>
        (f y).decide (hx.trans ((f x).small j)) fun k _ hk hy =>
        (f x*f y).decide (hy.trans ((f y).small k)) fun l _ hl hz => ?_
      have ht := hl.trans (hk.trans hj)
      have hap := ht.trans hs
      have ha := L.evaluate ((le_inf hap (hl.trans (hk.trans hx))).trans (act x j))
        ((le_inf hap (hl.trans hy)).trans (act y k))
        (X.product (hl.trans (hk.trans hx)) (hl.trans hy) hz)
      exact split_bit ((x*y).only ((le_inf hap (ht.trans hi)).trans (act _ _)) ha)
        (fun e => e.symm ▸ hz)
    refine joinEq (off _) (flipEq ?_)
    simpa only [one_mul] using mulEq (off x) (off y)
  refine ⟨MonoidHom.mk' f hm,fun x y r hr => ?_⟩
  constructor
  · intro he
    refine le_iInf fun i => over fun s hs hi => ?_
    refine (f x).decide ((hs.trans hr).trans h) fun j _ hj hx => ?_
    have ht := hj.trans (hs.trans hr)
    refine split_bit (x.only (hj.trans hi) ((le_inf ht hx).trans (act _ _))) fun e => ?_
    subst j
    exact (le_inf ht (X.transports (x := f x) (y := f y) (hj.trans (hs.trans he)) hx)).trans (act _ _)
  intro he
  refine le_iInf fun i => over fun s hs hi =>
    (f y).decide ((hs.trans hr).trans h) fun j _ hj hy => ?_
  have ht := hj.trans (hs.trans hr)
  have ha := L.transports (hj.trans (hs.trans he)) ((le_inf ht (hj.trans hi)).trans (act x i))
  exact split_bit (y.only ha ((le_inf ht hy).trans (act _ _))) fun e => e.symm ▸ hy

variable {V : ℕ → B} {t : Bool} {τ : Cardinal.{0}}

def Accept (p : B) (V : ℕ → B) (J : Type) (F : J → Fiber K B) :=
  ∀ (G : Type) [Group G], #G ≤ K → ∀ D : EqValue B G, SectionModels p V D →
    ∃ j, ∃ s : B, ⊥ < s ∧ s ≤ p ∧ ∃ m : G →* (F j).Point, ∀ x y, ∀ r ≤ s,
      r ≤ (F j).congruence.eq (m x) (m y) ↔ r ≤ D.eq x y

theorem accepts (hp : ⊥ < p) (hf : Family t p K V τ) :
    ∃ J : Type, #J = τ ∧ ∃ F : J → Fiber K B, Accept p V J F := by
  obtain ⟨J,H,hj,hg,_,hc⟩ := hf
  let F (j : J) : Fiber K B := ⟨H j,p,hg j,slot_nonempty second_regular.aleph0_le⟩
  refine ⟨J,hj,F,fun G _ hs D hm => ?_⟩
  let R := Roster.make D hs
  obtain ⟨j,hj⟩ := IU1631.positivePiece hp ((le_inf le_rfl (R.model hm)).trans (hc R.A))
  obtain ⟨f,he⟩ := IU1631.positivePiece hj inf_le_right
  let s := p ⊓ (⨆ f, arrowTest R.A (H j) f) ⊓ arrowTest R.A (H j) f
  have hu : s ≤ (F j).p := inf_le_left.trans inf_le_left
  let L := subfiber (F j) hu
  obtain ⟨e,he'⟩ := Fiber.lift_map (K := fib R s) (L := L) (F := f) rfl inf_le_right
  obtain ⟨v,hv⟩ := pad (F j) hu
  exact ⟨j,s,he,hu,v.comp (e.comp (pointHom R s)),fun x y _ h =>
    (hv _ _ _ h).trans ((he' _ _ _ h).symm.trans (pt_iff R h x y))⟩

end IU1639.NamedGroup.Successive

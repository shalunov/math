import SectionHosts1639

/-! Exact criterion for an ordinary realization on sections to induce a
single named embedding. It must preserve and reflect equality on every
subpiece, including pieces strictly smaller than the typing condition. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing
namespace IU1639.NamedGroup.Fiber
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
    {K L : Fiber κ B} {q : B} {i a : Slot κ} {F : Arrow κ B}

theorem common {x y : K.Point} (hx : q ≤ x.val i) (hy : q ≤ y.val i) :
    q ≤ K.equal x y := by
  refine le_iInf fun j => over fun _ hs hj => ?_
  exact split_bit (x.only (hs.trans hx) hj) fun he => he ▸ hs.trans hy

def Local (f : K.Point →* L.Point) : Prop :=
  ∀ x y, ∀ q ≤ K.p, q ≤ K.equal x y ↔ q ≤ L.equal (f x) (f y)

theorem Local.injective {f : K.Point →* L.Point} (hf : Local f) : Function.Injective f :=
  fun x y he => (K.eq_iff _ _).mp ((hf x y K.p le_rfl).mpr (he ▸ L.identical _))

theorem realize_map (he : K.p = L.p) (f : K.Point →* L.Point) (hf : Local f) :
    ∃ F, K.p ≤ arrowTest K.A L.A F := by
  let F : Arrow κ B := fun i a => ⨆ x : K.Point, x.val i ⊓ (f x).val a
  refine ⟨F,le_inf (le_inf (le_inf (le_inf ?_ ?_) ?_) ?_) ?_⟩
  · refine le_iInf fun i => le_iInf fun a => over fun _ _ h =>
      split_join h fun x _ _ hx => ?_
    exact hx.trans (inf_le_inf (x.typed i) ((f x).typed a))
  · refine le_iInf fun i => over fun _ hp hi => ?_
    obtain ⟨x,hx⟩ := K.extend_label hp i hi
    exact (f x).decide (hp.trans_eq he) fun a _ hs ha => le_iSup_of_le a
      (le_iSup_of_le x (le_inf (hs.trans hx) ha))
  · refine le_iInf fun i => le_iInf fun a => le_iInf fun b => over fun s hp h =>
      split_join (show s ≤ F i a from h.trans inf_le_left) fun x _ hx ha =>
      split_join (hx.trans (h.trans inf_le_right)) fun y _ hy hb => ?_
    have hq := (hy.trans hx).trans hp
    have hh := hy.trans ha
    have ht := (hf x y _ hq).mp (common (hh.trans inf_le_left) (hb.trans inf_le_left))
    exact (f y).only (L.transports ht (hh.trans inf_le_right)) (hb.trans inf_le_right)
  · refine le_iInf fun i => le_iInf fun j => le_iInf fun a => over fun s hp h =>
      split_join (show s ≤ F i a from h.trans inf_le_left) fun x _ hx ha =>
      split_join (hx.trans (h.trans inf_le_right)) fun y _ hy hb => ?_
    have hq := (hy.trans hx).trans hp
    have hh := hy.trans ha
    have ht := (hf x y _ hq).mpr (common (hh.trans inf_le_right) (hb.trans inf_le_right))
    exact y.only (K.transports ht (hh.trans inf_le_left)) (hb.trans inf_le_left)
  · refine le_iInf fun i => le_iInf fun j => le_iInf fun k => le_iInf fun a =>
      le_iInf fun b => le_iInf fun c => over fun s hp h => ?_
    have ha : s ≤ F i a := h.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
    have hb : s ≤ F j b := h.trans (inf_le_left.trans inf_le_right)
    have hc : s ≤ F k c := h.trans inf_le_right
    refine split_join ha fun x _ hx h₁ => split_join (hx.trans hb) fun y _ hy h₂ =>
      split_join ((hy.trans hx).trans hc) fun z _ hz h₃ => ?_
    have hq := (hz.trans hy).trans hx
    have h₁' := (hz.trans hy).trans h₁
    have h₂' := hz.trans h₂
    have hm := K.evaluate (h₁'.trans inf_le_left) (h₂'.trans inf_le_left)
      ((hq.trans h).trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
    have ht := (hf z (x*y) _ (hq.trans hp)).mp (common (h₃.trans inf_le_left) hm)
    rw [map_mul] at ht
    exact L.product (h₁'.trans inf_le_right) (h₂'.trans inf_le_right)
      (L.transports ht (h₃.trans inf_le_right))

theorem image_point (he : K.p = L.p) (h : K.p ≤ arrowTest K.A L.A F)
    (x : K.Point) : ∃ y : L.Point, ∀ i a, x.val i ⊓ y.val a ≤ F i a := by
  let v (a) := ⨆ i, x.val i ⊓ F i a
  have ht : L.p ≤ ⨆ a, v a := by
    refine x.decide he.ge fun i _ hs hi =>
      split_join (total_arrow ((hs.trans_eq he.symm).trans h) (hi.trans (x.typed _)))
        fun a _ ha hia => le_iSup_of_le a (le_iSup_of_le i (le_inf (ha.trans hi) hia))
  have ht' (a) : L.p ⊓ v a ≤ L.A.1 a := by
    refine split_join (show L.p ⊓ v a ≤ v a from inf_le_right) fun i _ hs hi => ?_
    exact arrow_range (((hs.trans inf_le_left).trans_eq he.symm).trans h) (hi.trans inf_le_right)
  obtain ⟨y,hy⟩ := L.select v ht ht'
  refine ⟨y,fun i a => split_join (show x.val i ⊓ y.val a ≤ v a from
    inf_le_right.trans (hy a)) fun j _ hj h' => ?_⟩
  exact split_bit (x.only (hj.trans inf_le_left) (h'.trans inf_le_left))
    fun e => e.symm ▸ h'.trans inf_le_right

theorem lift_map (he : K.p = L.p) (h : K.p ≤ arrowTest K.A L.A F) :
    ∃ f : K.Point →* L.Point, Local f := by
  choose f hf using image_point he h
  have mul (x y : K.Point) : f (x*y) = f x * f y := by
    refine Point.ext fun c => ?_
    have hp := ((f (x*y)).small c).trans_eq he.symm
    refine x.decide hp fun i _ hi hx => y.decide (hi.trans hp) fun j _ hj hy =>
      (x*y).decide ((hj.trans hi).trans hp) fun k _ hk hz => ?_
    have hu := (hk.trans hj).trans hi
    refine (f x).decide ((hu.trans hp).trans_eq he) fun a _ ha h₁ =>
      (f y).decide ((ha.trans (hu.trans hp)).trans_eq he) fun b _ hb h₂ => ?_
    have hv := hb.trans ha
    have hx' := ((hv.trans hk).trans hj).trans hx
    have hy' := (hv.trans hk).trans hy
    have hz' := hv.trans hz
    exact L.evaluate (hb.trans h₁) h₂ (mul_arrow ((hv.trans (hu.trans hp)).trans h)
      (K.product hx' hy' hz') ((le_inf hx' (hb.trans h₁)).trans (hf _ _ _))
      ((le_inf hy' h₂).trans (hf _ _ _)) ((le_inf hz' (hv.trans hu)).trans (hf _ _ _)))
  refine ⟨MonoidHom.mk' f mul,fun x y s hs => ?_⟩
  change s ≤ K.equal x y ↔ s ≤ L.equal (f x) (f y)
  constructor
  · intro e
    refine le_iInf fun a => over fun _ ht ha =>
      x.decide (ht.trans hs) fun i _ hi hx =>
      (f y).decide (((hi.trans ht).trans hs).trans_eq he) fun b _ hb hy => ?_
    have hr := (hb.trans hi).trans ht
    have hj := hb.trans hx
    have ht' := arrow_unique ((hr.trans hs).trans h)
      ((le_inf hj ((hb.trans hi).trans ha)).trans (hf x i a))
      ((le_inf (K.transports (hr.trans e) hj) hy).trans (hf y i b))
    exact split_bit ht' fun eq => eq.symm ▸ hy
  · intro e
    refine le_iInf fun i => over fun _ ht hi =>
      (f x).decide ((ht.trans hs).trans_eq he) fun a _ ha hx =>
      y.decide ((ha.trans ht).trans hs) fun j _ hj hy => ?_
    have hr := (hj.trans ha).trans ht
    have h₁ := hj.trans hx
    have ht' := inj_arrow ((hr.trans hs).trans h)
      ((le_inf ((hj.trans ha).trans hi) h₁).trans (hf x i a))
      ((le_inf hy (L.transports (hr.trans e) h₁)).trans (hf y j a))
    exact split_bit ht' fun eq => eq.symm ▸ hy

theorem arrow_iff (he : K.p = L.p) :
    (∃ F, K.p ≤ arrowTest K.A L.A F) ↔ ∃ f : K.Point →* L.Point, Local f :=
  ⟨fun ⟨_,h⟩ => lift_map he h,fun ⟨f,h⟩ => realize_map he f h⟩

end IU1639.NamedGroup.Fiber

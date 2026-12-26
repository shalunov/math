import LocalSections1639

/-! Group structure on the actual partial sections. Equality agrees with
pointwise equality of labels on every subcondition of the typing piece. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing
namespace IU1639.NamedGroup.Fiber
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q : B}
variable (K : Fiber κ B)

theorem hasInv (x : K.Point) : ∃ y : K.Point, y * x = 1 := by
  let u := (1 : K.Point)
  let F (j) := ⨆ i, ⨆ e, x.val i ⊓ u.val e ⊓ K.A.2 (j,i,e)
  have full : K.p ≤ ⨆ j, F j := by
    refine x.decide le_rfl fun i _ hs hi => u.decide hs fun e _ ht he => ?_
    have hu := K.unit_spec (he.trans (K.unit e)) ((ht.trans hi).trans (x.typed i))
    refine split_join (hu.trans inf_le_right) fun j _ hr hj => le_iSup_of_le j
      (le_iSup_of_le i (le_iSup_of_le e ?_))
    exact le_inf (hr.trans (le_inf (ht.trans hi) he)) hj
  have supp (j) : K.p ⊓ F j ≤ K.A.1 j := by
    refine split_join (show K.p ⊓ F j ≤ F j from inf_le_right) fun i _ hi h =>
      split_join h fun e _ he h' => ?_
    exact (K.support ((he.trans hi).trans inf_le_left) (h'.trans inf_le_right)).trans
      (inf_le_left.trans inf_le_left)
  obtain ⟨y,hy⟩ := K.select F full supp
  refine ⟨y,Eq.symm (Point.ext fun e => ?_)⟩
  refine y.decide (u.small e) fun j _ hs hj => split_join (hj.trans (hy j)) fun i _ hi h =>
    split_join h fun a _ ha h' => ?_
  have he := u.only ((ha.trans hi).trans hs) (h'.trans (inf_le_left.trans inf_le_right))
  refine split_bit he fun eq => ?_
  subst a
  exact K.evaluate ((ha.trans hi).trans hj) (h'.trans (inf_le_left.trans inf_le_left))
    (h'.trans inf_le_right)

instance : Group K.Point where
  inv x := (K.hasInv x).choose
  inv_mul_cancel x := (K.hasInv x).choose_spec
  one_mul x := by
    refine Eq.symm (Point.ext fun i => ?_)
    refine (1 : K.Point).decide (x.small i) fun e _ hi he => K.evaluate he hi ?_
    exact (K.unit_spec (he.trans (K.unit e)) (hi.trans (x.typed i))).trans
      (inf_le_left.trans inf_le_left)
  mul_one x := by
    refine Eq.symm (Point.ext fun i => ?_)
    refine (1 : K.Point).decide (x.small i) fun e _ hi he => K.evaluate hi he ?_
    exact (K.unit_spec (he.trans (K.unit e)) (hi.trans (x.typed i))).trans
      (inf_le_left.trans inf_le_right)
  mul_assoc x y z := by
    refine Point.ext fun c => ?_
    have hp := (x*y*z).small c
    refine x.decide hp fun i _ h₁ hi => y.decide (h₁.trans hp) fun j _ h₂ hj =>
      z.decide ((h₂.trans h₁).trans hp) fun k _ h₃ hk => ?_
    have ht := (h₃.trans h₂).trans h₁
    refine (x*y).decide (ht.trans hp) fun a _ h₄ ha =>
      (y*z).decide ((h₄.trans ht).trans hp) fun b _ h₅ hb => ?_
    have hv := h₅.trans h₄
    have hx := ((hv.trans h₃).trans h₂).trans hi
    have hy := (hv.trans h₃).trans hj
    have hz := hv.trans hk
    exact K.evaluate hx hb (K.assoc ((hv.trans ht).trans hp) (K.product hx hy (h₅.trans ha))
      (K.product hy hz hb) (K.product (h₅.trans ha) hz (hv.trans ht)))

def equal (x y : K.Point) : B := ⨅ i, x.val i ⇨ y.val i

theorem transports {x y : K.Point} (h : q ≤ K.equal x y) {i : Slot κ} (hi : q ≤ x.val i) :
    q ≤ y.val i := down (h.trans (iInf_le _ i)) hi

theorem symmetric (x y : K.Point) : K.equal x y ≤ K.equal y x := by
  refine le_iInf fun i => over fun s hs hi => x.decide (hi.trans (y.small i)) fun j _ ht hj => ?_
  have he := y.only (ht.trans hi) (K.transports (ht.trans hs) hj)
  exact split_bit he fun eq => eq.symm ▸ hj

theorem identical (x : K.Point) : q ≤ K.equal x x :=
  le_iInf fun _ => over fun _ _ h => h

theorem mult {x y z w : K.Point} (h : q ≤ K.equal x y) (g : q ≤ K.equal z w) :
    q ≤ K.equal (x*z) (y*w) := by
  refine le_iInf fun k => over fun _ hs hk =>
    x.decide (hk.trans ((x*z).small _)) fun i _ hi hx =>
    z.decide (hx.trans (x.small i)) fun j _ hj hz => ?_
  have hv := hj.trans hi
  exact K.evaluate (K.transports ((hv.trans hs).trans h) (hj.trans hx))
    (K.transports ((hv.trans hs).trans g) hz) (K.product (hj.trans hx) hz (hv.trans hk))

def congruence : EqValue B K.Point where
  eq := K.equal
  refl x := top_unique (K.identical x)
  symm x y := le_antisymm (K.symmetric x y) (K.symmetric y x)
  trans _ _ _ := le_iInf fun _ => over fun _ h h' =>
    K.transports (h.trans inf_le_right) (K.transports (h.trans inf_le_left) h')
  mul _ _ _ _ := K.mult inf_le_left inf_le_right
  inv x y := by
    have t := K.mult (K.mult (K.identical x⁻¹) (K.symmetric x y)) (K.identical y⁻¹)
    simpa only [mul_assoc,mul_inv_cancel,mul_one,inv_mul_cancel_left] using t

theorem read_inv {x : K.Point} {i j e : Slot κ} (hi : q ≤ x.val i)
    (he : q ≤ (1 : K.Point).val e) (ht : q ≤ K.A.2 (i,j,e)) : q ≤ (x⁻¹).val j := by
  have hp := hi.trans (x.small _)
  have hd := (K.support hp ht).trans (inf_le_left.trans inf_le_right)
  refine (x⁻¹).decide hp fun k s hs hk => ?_
  have hh := K.unit_spec (he.trans (K.unit e)) hd
  have hy : s ≤ (x⁻¹*x).val e := by rw [inv_mul_cancel];exact hs.trans he
  have hz := K.product hk (hs.trans hi) hy
  have hm := K.assoc (hs.trans hp) hz (hs.trans ht) (hs.trans
    (hh.trans (inf_le_left.trans inf_le_left)))
  have hu := K.unit_spec ((hs.trans he).trans (K.unit e)) (hk.trans ((x⁻¹).typed k))
  have ed := det ((hs.trans hp).trans K.valid) hm (hu.trans (inf_le_left.trans inf_le_right))
  exact split_bit ed fun eq => eq.symm ▸ hk

end IU1639.NamedGroup.Fiber

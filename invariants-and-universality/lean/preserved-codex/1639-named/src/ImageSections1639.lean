import SectionLaws1639
import RepresentLaws1639

/-! A map into any named host induces a genuine homomorphism into
its group of sections. Its kernel is exactly the given local congruence. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing
namespace IU1639.NamedGroup
universe u
variable {κ : Cardinal.{u}} {B S : Type u} [CompleteBooleanAlgebra B] [Group S]
    {p q : B} {H A : Table κ B} {F : Arrow κ B}

theorem arrow_range (hf : p ≤ arrowTest A H F) {x a : Slot κ} (h : p ≤ F x a) : p ≤ H.1 a := by
  have ht := hf.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  simp only [le_iInf_iff] at ht
  exact (down (ht x a) h).trans inf_le_right

theorem arrow_unique (hf : p ≤ arrowTest A H F) {x a b : Slot κ} (ha : p ≤ F x a)
    (hb : p ≤ F x b) : p ≤ bit B (a = b) := by
  have ht := hf.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  simp only [le_iInf_iff] at ht
  exact down (ht x a b) (le_inf ha hb)

namespace Roster
variable (U : Roster κ B S)

theorem functional (hf : p ≤ arrowTest U.A H F) {x y : S} {a b : Slot κ}
    (he : p ≤ U.D.eq x y) (ha : p ≤ U.action F x a) (hb : p ≤ U.action F y b) :
    p ≤ bit B (a = b) := by
  refine split_join ha fun i _ hi hxi => split_join (hi.trans hb) fun j _ hj hyj => ?_
  have eq := (hj.trans hi).trans he
  have h₁ := hj.trans hxi
  have h₂ := hyj.trans inf_le_left
  have h₃ : _ ≤ U.atLabel x j :=
    le_inf (h₂.trans inf_le_left) (U.step eq (h₂.trans inf_le_right))
  refine split_bit (U.point (h₁.trans inf_le_left) h₃) fun e => ?_
  subst j
  exact arrow_unique ((hj.trans hi).trans hf) (h₁.trans inf_le_right) (hyj.trans inf_le_right)

theorem image (K : Fiber κ B) (hf : K.p ≤ arrowTest U.A K.A F) :
    ∃ f : S →* K.Point, ∀ x y, f x = f y ↔ K.p ≤ U.D.eq x y := by
  have pick (x : S) : ∃ v : K.Point, ∀ a, v.val a ≤ U.action F x a := by
    refine K.select _ ?_ ?_
    · refine U.choose_label x fun i s hs hi => ?_
      refine split_join (total_arrow (hs.trans hf) (i := i) (hi.trans inf_le_left)) ?_
      exact fun a _ ht ha => le_iSup_of_le a (le_iSup_of_le i (le_inf (ht.trans hi) ha))
    · intro a
      refine split_join (show K.p ⊓ U.action F x a ≤ U.action F x a from inf_le_right)
        fun i _ hs hi => ?_
      exact arrow_range ((hs.trans inf_le_left).trans hf) (hi.trans inf_le_right)
  choose f h using pick
  have mul (x y : S) : f x * f y = f (x*y) := by
    refine Fiber.Point.ext fun c => ?_
    have hp := (f x * f y).small c
    refine (f x).decide hp fun a _ ha hx => (f y).decide (ha.trans hp) fun b _ hb hy => ?_
    have ht := hb.trans ha
    have hm := K.product (hb.trans hx) hy ht
    have hh := (ht.trans hp).trans hf
    have hd := U.product_image hh ((hb.trans hx).trans (h x a)) (hy.trans (h y b))
    refine split_join hd fun d _ hs h' => (f (x*y)).decide ((hs.trans ht).trans hp) fun e _ hr he => ?_
    have hu := hr.trans hs
    have h₁ := det (((hu.trans ht).trans hp).trans K.valid) (hu.trans hm)
      (hr.trans (h'.trans inf_le_right))
    have h₂ := U.functional (hu.trans hh) (U.refl (x*y)) (hr.trans (h'.trans inf_le_left))
      (he.trans (h _ e))
    exact split_bit h₁ fun ec => split_bit h₂ fun ed => (ec.trans ed).symm ▸ he
  refine ⟨MonoidHom.mk' f (fun x y => (mul x y).symm),fun x y => ?_⟩
  change f x = f y ↔ _
  constructor
  · intro he
    refine (f x).decide le_rfl fun i _ hs hi => ?_
    exact U.reflects (hs.trans hf) (hi.trans (h x _)) ((he ▸ hi : _ ≤ (f y).val i).trans (h y _))
  · intro he
    refine Fiber.Point.ext fun a => ?_
    have hp := (f x).small a
    refine (f y).decide hp fun b _ hs hb => ?_
    have ht := hs.trans hp
    have eq := U.functional (ht.trans hf) (ht.trans he) (hs.trans (h x a)) (hb.trans (h y b))
    exact split_bit eq fun e => e.symm ▸ hb

end Roster
end IU1639.NamedGroup

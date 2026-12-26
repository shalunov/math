import Representatives1639

/-! Read noncommutation from the target multiplication graph alone.
The map relation on a condition need not decide even one source label
on that entire condition. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU1632 IU1638
namespace IU1639.NamedGroup
universe u v
variable {κ : Cardinal.{u}} {B S : Type u} [CompleteBooleanAlgebra B] [Group S]
    {p q : B} {A H : Table κ B} {F : Arrow κ B}

def central {B : Type v} [CompleteBooleanAlgebra B] (A : Table κ B) (i j : Slot κ) : B :=
  ⨆ z, A.2 (i,j,z) ⊓ A.2 (j,i,z)

theorem total_arrow (hf : p ≤ arrowTest A H F) {i : Slot κ} (hi : p ≤ A.1 i) :
    p ≤ ⨆ x, F i x :=
  down ((hf.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))).trans
    (iInf_le _ i)) hi

theorem mul_arrow (hf : p ≤ arrowTest A H F) {i j k a b c : Slot κ}
    (hm : p ≤ A.2 (i,j,k)) (hi : p ≤ F i a) (hj : p ≤ F j b) (hk : p ≤ F k c) :
    p ≤ H.2 (a,b,c) := by
  have ht := hf.trans inf_le_right
  simp only [le_iInf_iff] at ht
  exact down (ht i j k a b c) (le_inf (le_inf (le_inf hm hi) hj) hk)

theorem inj_arrow (hf : p ≤ arrowTest A H F) {i j a : Slot κ}
    (hi : p ≤ F i a) (hj : p ≤ F j a) : p ≤ bit B (i = j) := by
  have ht := hf.trans (inf_le_left.trans inf_le_right)
  simp only [le_iInf_iff] at ht
  exact down (ht i j a) (le_inf hi hj)

theorem det (hh : p ≤ groupTest H) {x y z w : Slot κ} (hz : p ≤ H.2 (x,y,z))
    (hw : p ≤ H.2 (x,y,w)) : p ≤ bit B (z = w) := by
  have ht := hh.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  simp only [le_iInf_iff] at ht
  exact down (ht x y z w) (le_inf hz hw)

namespace Roster
variable (U : Roster κ B S)

def action (F : Arrow κ B) (x : S) (a : Slot κ) := ⨆ i, U.atLabel x i ⊓ F i a

theorem labels (hk : ℵ₀ ≤ κ) (hf : p ≤ arrowTest U.A H F) (x : S) :
    ∃ L : Index B (Slot κ), ∀ i, p ⊓ L.piece i ≤ U.action F x i := by
  let : Nonempty (Slot κ) := slot_nonempty hk
  apply Index.select
  refine U.choose_label x fun i s hs hi => ?_
  refine split_join (total_arrow (hs.trans hf) (i := i) (hi.trans inf_le_left)) ?_
  exact fun a _ ht ha => le_iSup_of_le a (le_iSup_of_le i (le_inf (ht.trans hi) ha))

theorem product_image (hf : p ≤ arrowTest U.A H F) {x y : S} {a b : Slot κ}
    (hx : p ≤ U.action F x a) (hy : p ≤ U.action F y b) :
    p ≤ ⨆ c, U.action F (x*y) c ⊓ H.2 (a,b,c) := by
  refine split_join hx fun i _ hi hxi => split_join (hi.trans hy) fun j _ hj hyj => ?_
  refine U.choose_label (x*y) fun k _ hk hxy => ?_
  have he := ((hk.trans hj).trans hi).trans hf
  refine split_join (total_arrow he (i := k) (hxy.trans inf_le_left)) fun c _ hc hkc =>
    le_iSup_of_le c (le_inf (le_iSup_of_le k (le_inf (hc.trans hxy) hkc)) ?_)
  have xt := ((hc.trans hk).trans hj).trans hxi
  have yt := (hc.trans hk).trans hyj
  exact mul_arrow (hc.trans he)
    (U.product (xt.trans inf_le_left) (yt.trans inf_le_left) (hc.trans hxy))
    (xt.trans inf_le_right) (yt.trans inf_le_right) hkc

theorem reflects (hf : p ≤ arrowTest U.A H F) {x y : S} {a : Slot κ}
    (hx : p ≤ U.action F x a) (hy : p ≤ U.action F y a) : p ≤ U.D.eq x y := by
  refine split_join hx fun i _ hi hxi => split_join (hi.trans hy) fun j _ hj hyj => ?_
  have ht := hj.trans hxi
  have he := inj_arrow ((hj.trans hi).trans hf) (ht.trans inf_le_right) (hyj.trans inf_le_right)
  refine split_bit he fun e => ?_
  subst j
  exact U.step (ht.trans (inf_le_left.trans inf_le_right))
    (U.back (hyj.trans (inf_le_left.trans inf_le_right)))

theorem central_iff (hh : p ≤ groupTest H) (hf : p ≤ arrowTest U.A H F)
    {x y : S} {a b : Slot κ} (hx : p ≤ U.action F x a) (hy : p ≤ U.action F y b) :
    p ≤ central H a b ↔ p ≤ U.D.eq (x*y) (y*x) := by
  constructor
  · intro h
    refine split_join h fun c _ hc hxy => ?_
    have h₁ := U.product_image hf hx hy
    have h₂ := U.product_image hf hy hx
    refine split_join (hc.trans h₁) fun d _ hd hd' =>
      split_join ((hd.trans hc).trans h₂) fun e _ he he' => ?_
    have hq := (he.trans hd).trans hc
    have ht := (he.trans hd).trans hxy
    have h₃ := det (hq.trans hh) (ht.trans inf_le_left) ((he.trans hd').trans inf_le_right)
    have h₄ := det (hq.trans hh) (ht.trans inf_le_right) (he'.trans inf_le_right)
    refine split_bit h₃ fun ec => split_bit h₄ fun ed => ?_
    subst d e
    exact U.reflects (hq.trans hf) ((he.trans hd').trans inf_le_left) (he'.trans inf_le_left)
  · intro h
    refine split_join hx fun i _ hi hxi => split_join (hi.trans hy) fun j _ hj hyj => ?_
    refine U.choose_label (x*y) fun k _ hk hxy => ?_
    have hs := (hk.trans hj).trans hi
    refine split_join (total_arrow (hs.trans hf) (i := k) (hxy.trans inf_le_left))
      fun c _ hc hkc => le_iSup_of_le c ?_
    have xt := ((hc.trans hk).trans hj).trans hxi
    have yt := (hc.trans hk).trans hyj
    have he := (hc.trans hs).trans hf
    have h₁ := hc.trans hxy
    have h₂ : _ ≤ U.atLabel (y*x) k := le_inf (h₁.trans inf_le_left)
      (U.step (U.back ((hc.trans hs).trans h)) (h₁.trans inf_le_right))
    exact le_inf (mul_arrow he (U.product (xt.trans inf_le_left) (yt.trans inf_le_left) h₁)
      (xt.trans inf_le_right) (yt.trans inf_le_right) hkc)
      (mul_arrow he (U.product (yt.trans inf_le_left) (xt.trans inf_le_left) h₂)
      (yt.trans inf_le_right) (xt.trans inf_le_right) hkc)

end Roster
end IU1639.NamedGroup

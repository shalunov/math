import NamedReflection1639

/-! A shared host, ladder and address force identical branch bits.
The two reflections may use different local refinements. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {B Y : Type} [CompleteBooleanAlgebra B] {p q r : B}
variable {L : Ladder} {T : Test B Y}

def topTag (L : Ladder) := intervalDistinctTags second_regular first_lt_second L.ladder

def roof (L : Ladder) (i : Tag) (ξ : Rung) : Tag :=
  let : NoMaxOrder Rung := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  L.ladder i (Order.succ ξ)

def zone (L : Ladder) (i : Tag) (ξ : Rung) := Set.Ioo (L.ladder i ξ) (roof L i ξ)

def sign (b : Bool) (x : B) := if b then x else xᶜ

structure Pattern (T : Test B Y) (L : Ladder) (s : Rung → B) (p : B) (a : Tag → Y) : Prop where
  pair : ∀ i ξ x, x ∈ zone L i ξ → ∀ b q, q ≤ p → q ≤ sign b (s ξ) →
    q ≤ T.phi b (a x) (a (topTag L i))
  excludes : ∀ i ξ x z, x ∈ zone L i ξ → z ∈ zone L i ξ → x < z →
    ∀ (w : Y) q, ⊥ < q → q ≤ p → q ≤ (s ξ)ᶜ →
      q ≤ T.phi false (a x) w → q ≤ T.phi true w (a z) →
      q ≤ T.phi true w (a (topTag L i)) → False

theorem hop {a c : Tag → Y} {z x k : Tag} {b : Bool} (ha : T.Closed a p z)
    (hc : T.Closed c q z) (hr : ⊥ < r) (hp : r ≤ p) (hq : r ≤ q)
    (hx : x < z) (hk : z < k) (h : r ≤ T.phi b (a x) (c k)) :
    ∃ j, x < j ∧ j < z ∧ ∃ d, ⊥ < d ∧ d ≤ r ∧ d ≤ T.phi b (a x) (c j) := by
  obtain ⟨u,hu⟩ := refine_sup (hp.trans (ha.1 x hx)) hr
  have ht : r ⊓ T.eq (a x) (T.v u.val) ≤ T.phi b (T.v u.val) (c k) := (le_inf inf_le_right (inf_le_left.trans h)).trans (T.changeL _ _ _ _)
  have hs := (le_inf (inf_le_left.trans hq) ht).trans
    (hc.2 u.val u.property x hx k (hx.trans hk) b)
  obtain ⟨j,hj⟩ := refine_sup hs hu
  exact ⟨j.val,j.property.1,j.property.2,_,hj,inf_le_left.trans inf_le_left,
    (le_inf ((inf_le_left.trans inf_le_right).trans (T.sym _ _)) inf_le_right).trans
      (T.changeL _ _ _ _)⟩

theorem conflict {s t : Rung → B} {a c : Tag → Y} {i j : Tag}
    (hs : Pattern T L s p a) (ht : Pattern T L t q c)
    (hsa : T.Seal L a p i j) (htc : T.Seal L c q i j)
    (ξ : Rung) (hr : ⊥ < r) (hp : r ≤ p) (hq : r ≤ q)
    (h0 : r ≤ (s ξ)ᶜ) (h1 : r ≤ t ξ) : False := by
  let : NoMaxOrder Rung := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  have hi : L.ladder i ξ < roof L i ξ := L.mono i (Order.lt_succ _)
  have hk : roof L i ξ < topTag L i :=
    intervalDistinctTags_above second_regular first_lt_second L.ladder i _
  obtain ⟨x,hx,hx'⟩ := interval_between_limit hi (L.limit i (Order.succ ξ))
  have he : r ≤ T.eq (a (topTag L i)) (c (topTag L i)) :=
    (le_inf (hp.trans hsa.2) ((hq.trans htc.2).trans (T.sym _ _))).trans (T.trans _ _ _)
  have ha := hs.pair i ξ x ⟨hx,hx'⟩ false r hp h0
  have hφ := (le_inf he ha).trans (T.changeR _ _ _ _)
  have hA := hsa.1 (Order.succ ξ)
  have hC := htc.1 (Order.succ ξ)
  obtain ⟨y,hxy,hy,d,hd,hdr,hdy⟩ := hop hA hC hr hp hq hx' hk hφ
  have hc := ht.pair i ξ y ⟨hx.trans hxy,hy⟩ true d (hdr.trans hq) (hdr.trans h1)
  have hψ := (le_inf ((hdr.trans he).trans (T.sym _ _)) hc).trans (T.changeR _ _ _ _)
  obtain ⟨z,hyz,hz,e,hen,hed,hez⟩ := hop hC hA hd (hdr.trans hq) (hdr.trans hp) hy hk hψ
  exact hs.excludes i ξ x z ⟨hx,hx'⟩ ⟨(hx.trans hxy).trans hyz,hz⟩
    (hxy.trans hyz) (c y) e hen (hed.trans (hdr.trans hp)) (hed.trans (hdr.trans h0))
    (hed.trans hdy) hez (hed.trans hψ)

theorem same_branch {s t : Rung → B} {a c : Tag → Y} {i j : Tag}
    (hs : Pattern T L s p a) (ht : Pattern T L t q c)
    (hsa : T.Seal L a p i j) (htc : T.Seal L c q i j) :
    p ⊓ q ≤ finalSameBits s t := by
  apply le_iInf
  intro ξ
  refine le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
  · by_contra hn
    exact conflict ht hs htc hsa ξ (positive_difference hn)
      (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (inf_le_left.trans (inf_le_left.trans inf_le_left)) inf_le_right
      (inf_le_left.trans inf_le_right)
  by_contra hn
  exact conflict hs ht hsa htc ξ (positive_difference hn)
    (inf_le_left.trans (inf_le_left.trans inf_le_left))
    (inf_le_left.trans (inf_le_left.trans inf_le_right)) inf_le_right
    (inf_le_left.trans inf_le_right)

end IU1639.NamedGroup.Successive

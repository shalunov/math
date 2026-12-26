import IU1635Support
import IU1637Omitted

/-! The retained order erases two lower rows. It keeps the entire
top and the entire auxiliary factor. A fresh row with the combined
payload supplies one simultaneous reduction in the *joint* order. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}

variable {P C : Type u} [Preorder P] [Preorder C]
local notation "V" => Stage (succ ν)
local notation "I" => Stage ν
local notation "T" => Stage θ
local notation "U" => TopRows T ν
local notation "L" => Row T V ν
local notation "B" => PosetRO P

theorem fresh {X : Type u} {K : Set X} (h : #K < #X) : ∃ a, a ∉ K := by
  by_contra! ha
  rw [eq_univ_of_forall ha,mk_univ] at h
  exact lt_irrefl _ h

namespace Joint
variable (e : P ≃o C × Prep θ ν)
abbrev top (p : P) : U := (e p).2.val.1
abbrev low (p : P) : L := (e p).2.val.2
abbrev rows (p : P) : Set T := (low e p).dom

def pack (c : C) (t : U) (l : L) (hl : CoversLower t l) : P :=
  e.symm (c,⟨(t,l),hl⟩)

@[simp] theorem read_pack (c : C) (t : U) (l : L) (hl : CoversLower t l) :
    e (pack e c t l hl) = (c,⟨(t,l),hl⟩) := e.apply_symm_apply _

theorem pack_le {p : P} {c : C} {t : U} {l : L} {hl : CoversLower t l}
    (hc : c ≤ (e p).1) (ht : t ≤ top e p) (hd : l ≤ low e p) :
    pack e c t l hl ≤ p := by
  rw [← e.le_iff_le,read_pack]
  exact ⟨hc,ht,hd⟩

theorem low_mono {p q : P} (h : q ≤ p) : low e q ≤ low e p := (e.monotone h).2.2

def Keep (K : Set T) : Set P := {p | rows e p ⊆ K}

def project (K : Set T) (p : P) : ↥(Keep e K) := by
  have hl : CoversLower (top e p) (retainRows K (low e p)) := by
    intro a
    by_cases ha : a ∈ K
    · rw [retained_here _ _ ha]
      exact (e p).2.property a
    · rw [retained_there _ _ ha]
      exact empty_subset _
  refine ⟨pack e (e p).1 _ _ hl,?_⟩
  change (e _).2.val.2.dom ⊆ K
  rw [read_pack]
  exact inter_subset_right

theorem project_le {p q : P} {K : Set T} (hp : p ∈ Keep e K) (hq : q ≤ p) :
    (project e K q).val ≤ p := by
  have h := e.monotone hq
  apply pack_le e h.1 h.2.1
  have he : retainRows K (low e p) = low e p := by
    apply Row.ext (inter_eq_left.mpr hp)
    funext a
    by_cases ha : a ∈ K
    · exact retained_here _ _ ha
    · exact (retained_there _ _ ha).trans ((low e p).off_dom a (fun hx => ha (hp hx))).symm
  exact (retain_le K (low_mono e hq)).trans_eq he

theorem common (h : Hyp (succ ν) θ ν) {K : Set T} (hK : #(Kᶜ : Set T) < θ)
    {p q : P} (hc : (e p).1 = (e q).1) (ht : top e p = top e q)
    (he : retainRows K (low e p) = retainRows K (low e q)) :
    ∃ r : ↥(Keep e K), IU1637.Reduces (Keep e K) r p ∧ IU1637.Reduces (Keep e K) r q := by
  classical
  let D := Kᶜ ∪ (top e p).dom ∪ rows e p ∪ rows e q
  have small : #D < θ := (mk_union_le _ _).trans_lt (add_lt_of_lt h.big
    ((mk_union_le _ _).trans_lt (add_lt_of_lt h.big
      ((mk_union_le _ _).trans_lt (add_lt_of_lt h.big hK
        ((top e p).dom_small.trans h.large)))
      ((low e p).dom_small.trans (h.nu.trans h.large))))
    ((low e q).dom_small.trans (h.nu.trans h.large)))
  obtain ⟨c,hc'⟩ := fresh (small.trans_eq (mk_ord_toType θ).symm)
  simp only [D,mem_union,mem_compl_iff,not_or,not_not] at hc'
  let S := payload (low e p) ∪ payload (low e q)
  have hs : #S < ν := (mk_union_le _ _).trans_lt (add_lt_of_lt h.reg.aleph0_le
    (payload_card_lt h.reg _) (payload_card_lt h.reg _))
  let t := addClone h.omega (top e p) c S (hs.trans h.nu)
  let l := addClone h.reg.aleph0_le (retainRows K (low e p)) c S hs
  have htp : t ≤ top e p := clone_le _ _ _ _ hc'.1.1.2
  have hl : CoversLower t l := by
    intro a
    unfold l t
    by_cases ha : a = c
    · subst a
      rw [clone_here,clone_here]
    rw [clone_there _ _ _ _ ha,clone_there _ _ _ _ ha]
    by_cases hak : a ∈ K
    · rw [retained_here _ _ hak]
      exact (e p).2.property a
    · rw [retained_there _ _ hak]
      exact empty_subset _
  let r := pack e (e p).1 t l hl
  have hr : r ∈ Keep e K := by
    change (e r).2.val.2.dom ⊆ K
    rw [show e r = _ from read_pack e _ _ _ hl]
    exact insert_subset hc'.1.1.1 inter_subset_right
  have red (x : P) (hcx : (e p).1 = (e x).1) (htx : top e p = top e x)
      (her : retainRows K (low e p) = retainRows K (low e x))
      (hx : c ∉ rows e x) (hsx : payload (low e x) ⊆ S) :
      IU1637.Reduces (Keep e K) ⟨r,hr⟩ x := by
    intro w hw
    have hw' := e.monotone (show w.val ≤ r from hw)
    rw [show e r = _ from read_pack e _ _ _ hl] at hw'
    have hu : top e w.val ≤ top e x := hw'.2.1.trans (htp.trans_eq htx)
    let z := restoreRows h.reg.aleph0_le K (low e x) (low e w.val)
    have hz : CoversLower (top e w.val) z := by
      intro a
      unfold z
      by_cases ha : a ∈ K
      · rw [restored_here _ _ _ _ ha]
        exact (e w.val).2.property a
      · rw [restored_there _ _ _ _ ha]
        exact ((e x).2.property a).trans (value_mono hu a)
    have zw : z ≤ low e w.val := by
      refine ⟨fun _ hy => Or.inr hy,?_,?_⟩
      · intro a
        by_cases ha : a ∈ K
        · exact (restored_here _ _ _ _ ha).symm.subset
        · rw [(low e w.val).off_dom _ (fun hx' => ha (w.property hx'))]
          exact empty_subset _
      · intro a ha b hb _
        unfold z
        rw [restored_here _ _ _ _ (w.property ha),restored_here _ _ _ _ (w.property hb)]
    have zx : z ≤ low e x := restored_le _ _ _ _ hx S hs hsx (by rw [← her]; exact hw'.2.2)
    exact ⟨pack e (e w.val).1 _ z hz,pack_le e le_rfl le_rfl zw,
      pack_le e (hw'.1.trans_eq hcx) hu zx⟩
  exact ⟨⟨r,hr⟩,red p rfl rfl rfl hc'.1.2 subset_union_left,
    red q hc ht he hc'.2 subset_union_right⟩

theorem complete (h : Hyp (succ ν) θ ν) {K : Set T} (hK : #(Kᶜ : Set T) < θ) :
    IU1637.Complete (Keep e K) where
  reflectCompat := by
    rintro p q ⟨r,hr,hq⟩
    exact ⟨project e K r,project_le e p.property hr,project_le e q.property hq⟩
  reduction := by
    intro p
    obtain ⟨r,hr,_⟩ := common e h hK (p := p) (q := p) rfl rfl rfl
    exact ⟨r,hr⟩

end Joint
end IU1635

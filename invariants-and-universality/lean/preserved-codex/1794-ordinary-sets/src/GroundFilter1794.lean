import GroundDecoding1794

/-! The ground really contains the forcing order on the surviving
conditions. Every dense set of that ground is met, and the same filter,
coded with its ground keys, is in the ordinary extension. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}


def carrierCode (P : Type u) : PSet.{u} := .mk P Raw.label
def orderCode (P : Type u) [Preorder P] : PSet.{u} :=
  .mk {s : P × P // s.1 ≤ s.2} fun s => groundPair (Raw.label s.val.1) (Raw.label s.val.2)

def pick (P : Type u) (a : PSet.{u}) : Set P := {p | Raw.label p ∈ a}
def filterName (e : Presentation P B) : Name B :=
  .sup P (fun p => keyName B p) e.image

def GroundGeneric (H : FilterOn M P) : Prop :=
  let C := old M (carrierCode P)
  let R := old M (orderCode P)
  C ∈ base M ∧ R ∈ base M ∧
  (∀ x, x ∈ C ↔ ∃ p : P, Has M p ∧ x.Equiv (key M p)) ∧
  (∀ p : P, Has M p → ∀ q : P, Has M q → (pairSet (key M p) (key M q) ∈ R ↔ p ≤ q)) ∧
  (∃ g ∈ extension H, ∀ x, x ∈ g ↔ ∃ p ∈ H.carrier, x.Equiv (key M p)) ∧
  (∀ D ∈ base M, (∀ x ∈ C, ∃ y ∈ C, y ∈ D ∧ pairSet y x ∈ R) →
    ∃ p ∈ H.carrier, key M p ∈ D)

theorem of_eq {a b : SetObj.{u}} (h : a = b) : a.Equiv b := h ▸ PSet.Equiv.refl _

theorem generic (e : Presentation P B) (κ θ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ H : FilterOn M P, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      Chart e H m → Faithful e H → GroundGeneric H := by
  have h : ∀ᶠ M in club, ∀ a : PSet.{u}, Own M a → ¬Dense (pick P a) →
      ∃ p : P, Has M p ∧ ¬∃ q ∈ pick P a, q ≤ p := by
    apply diagonal
    intro a
    by_cases hd : Dense (pick P a)
    · exact Eventually.of_forall fun _ hn => (hn hd).elim
    obtain ⟨p,hp⟩ := not_forall.mp hd
    exact (has p).mono fun _ h' _ => ⟨_,h',hp⟩
  filter_upwards [h,diagonal fun a => has (pick P a),coding e,own (carrierCode P),
    own (orderCode P),own (filterName e)] with M hw hd d hc hr hf H G m c f
  have hc' (x : SetObj.{u}) :
      x ∈ old M (carrierCode P) ↔ ∃ p : P, Has M p ∧ x.Equiv (key M p) := old_mem _ _
  have hr' (p : P) (hp : Has M p) (q : P) (hq : Has M q) :
      pairSet (key M p) (key M q) ∈ old M (orderCode P) ↔ p ≤ q := by
    unfold key
    rw [← PSet.Mem.congr_left (c.oldPair (d.label _ hp) (d.label _ hq)),
      c.oldMem (c.cl.pairs _ (d.label _ hp) _ (d.label _ hq)) hr,PSet.mem_def]
    constructor
    · rintro ⟨s,hs⟩
      change (groundPair _ _).Equiv (groundPair (Raw.label s.val.1) (Raw.label s.val.2)) at hs
      obtain ⟨ep,eq⟩ := groundPair_inj hs
      rw [Raw.label_inj p _ ep,Raw.label_inj q _ eq]
      exact s.property
    · intro h'
      exact ⟨⟨(p,q),h'⟩,.refl _⟩
  refine ⟨(base_mem _).mpr ⟨_,hc,.refl _⟩,(base_mem _).mpr ⟨_,hr,.refl _⟩,hc',hr',
    ⟨_,c.eval_in d hf,?_⟩,?_⟩
  · intro x
    rw [eval_mem]
    constructor
    · rintro ⟨p,hp,hp',ez⟩
      exact ⟨_,f p hp hp',ez.trans (of_eq (eval_check e H (Raw.label p)))⟩
    · rintro ⟨p,hp,ez⟩
      exact ⟨p,H.inside _ hp,⟨p,hp,le_rfl⟩,ez.trans (of_eq (eval_check e H _).symm)⟩
  · intro D hD hden
    obtain ⟨a,ha,ea⟩ := (base_mem _).mp hD
    have he (p : P) (hp : Has M p) : key M p ∈ D ↔ p ∈ pick P a :=
      (PSet.Mem.congr_right ea).trans (c.oldMem (d.label _ hp) ha)
    have hda : Dense (pick P a) := by
      by_contra hn
      obtain ⟨p,hp,hq⟩ := hw _ ha hn
      obtain ⟨y,hy,hD',hl⟩ := hden _ ((hc' _).mpr ⟨_,hp,.refl _⟩)
      obtain ⟨q,hq',ey⟩ := (hc' _).mp hy
      exact hq ⟨q,(he _ hq').mp ((PSet.Mem.congr_left ey).mp hD'),
        (hr' _ hq' _ hp).mp ((PSet.Mem.congr_left (pairSet_congr ey (.refl _))).mp hl)⟩
    obtain ⟨p,hp,hm⟩ := H.meets _ (hd _ ha) hda
    exact ⟨p,hp,(he _ (H.inside _ hp)).mpr hm⟩

end IU1794.Extension.Internal.Ordinary
end

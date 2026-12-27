import CanonicalFold1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

open InvariantsUniversality.MissingColors
variable {D E : Type u}

def linkCode (f : D → E) : PSet.{u} :=
  .mk D fun s => groundPair (IU1632.Raw.label s) (IU1632.Raw.label (f s))

variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}

def axisOf (X : I → Type u) (i : I) (s : sites X) := s.2 i
def faceOf (X : I → Type u) (i : I) (s : sites X) := tag X s.2 i

structure SlotNames (M : Hull.{u}) (X : I → Type u) : Prop where
  seed : ∃ x : Tuple X, Has M x
  site : Own M (carrierCode (sites X))
  face : Own M (carrierCode (TaggedFace X))
  axis : ∀ i, Own M (carrierCode (X i))
  proj : ∀ i, Own M (linkCode (axisOf X i))
  drop : ∀ i, Own M (linkCode (faceOf X i))

theorem slotNames [Fintype I] (hk : ℵ₀ ≤ κ) (g : Ground X κ θ) :
    ∀ᶠ M in club, SlotNames M X := by
  obtain ⟨w,bad⟩ := g.obstruction
  have pos : 0 < κ.ord.cof := Ordinal.cof_pos.mpr (ord_pos.mpr (aleph0_pos.trans_le hk))
  have r : Nonempty (Rank κ) := mk_ne_zero_iff.mp (by rw [rank_card]; exact pos.ne')
  have h : Nonempty (Tuple X) := by
    by_contra z
    exact bad ⟨fun _ _ => Classical.choice r,fun x => (z ⟨x⟩).elim⟩
  obtain ⟨x⟩ := h
  filter_upwards [has x,own (carrierCode (sites X)),own (carrierCode (TaggedFace X)),
    each (fun M i => Own M (carrierCode (X i))) (fun _ => own _),
    each (fun M i => Own M (linkCode (axisOf X i))) (fun _ => own _),
    each (fun M i => Own M (linkCode (faceOf X i))) (fun _ => own _)] with M a b d f p q
  exact ⟨⟨x,a⟩,b,d,f,p,q⟩

variable {P : Type u} [Preorder P] {e : Presentation P B} {F : FilterOn M P}

/-- Require the two ground graphs for the very axes furnishing the old exact result. -/
def Enriched (e : Presentation P B) (F : FilterOn M P) (κ θ : Cardinal.{u}) (n : ℕ) :=
  ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I) (X : I → Type u), Fintype.card I = n ∧
    Full.OnAxes B κ θ X ∧ Reflection e F X κ ∧ (∃ G : Generic M B, Domains G κ X) ∧
    Exact (extension F) θ (view e F X κ) ∧ SlotNames M X ∧ FaceClosed M X

theorem enriched (e : Presentation P B) (hk : ℵ₀ ≤ κ) (ht : IU1631.Result B κ)
    (hb : ℵ₀ ≤ θ) (all : Full.AllNames B κ θ) :
    ∀ᶠ M in club, ∀ F : FilterOn M P, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      Link e F m → G.holds (Full.continuum B κ) → ∀ n : ℕ, 2 ≤ n → Enriched e F κ θ n := by
  have h : ∀ᶠ M in club, ∀ n : ULift.{u} ℕ, 2 ≤ n.down →
      ∀ F : FilterOn M P, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
        Link e F m → Size G (Cantor B) κ → Enriched e F κ θ n.down := by
    apply each
    intro n
    by_cases hn : 2 ≤ n.down
    · obtain ⟨I,hi,hnt,X,he,hx⟩ := all.2.2 _ hn
      filter_upwards [reflection X κ θ e,interpreted hk ht hb all.1 hx.ground,
        any_axes (B := B) κ θ X,slotNames hk hx.ground,face_closed X] with M r i a s t _ F G m l hr
      obtain ⟨d,u⟩ := a G m (i G hr).number
      exact ⟨I,hi,hnt,X,he,hx,r F G m l d,⟨G,d⟩,l.exact d u,s,t⟩
    · exact Eventually.of_forall fun _ h' => (hn h').elim
  have ct := Full.continuumT (B := B) κ
  unfold Truth at ct
  filter_upwards [h,ct] with M ha hc F G m l hr n hn
  exact ha ⟨n⟩ hn F G m l ((hc G).mp hr)

end IU1795.Ordinary.Transport
end

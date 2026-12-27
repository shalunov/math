import GroundQuantifiers1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

open EastonGround
variable {P : Type u} [Preorder P]

/-- A fragment can meet all its dense sets while retaining a particular
condition. Pull back dense sets to the cone, then close upwards in P. -/
theorem through (p : P) :
    ∀ᶠ M in club, M.Countable → ∃ H : FilterOn M P, p ∈ H.carrier := by
  let _ : Nonempty (Set.Iic p) := ⟨⟨p,le_rfl⟩⟩
  filter_upwards [filter_exists (P := Set.Iic p),has p,
    diagonalS fun s : Set P => has ((Subtype.val : Set.Iic p → P) ⁻¹' s),
    diagonalS fun a : Set.Iic p => has a.val] with M q hp pre val hc
  obtain ⟨F⟩ := q hc
  let H := {r : P | Has M r ∧ ∃ a ∈ F.carrier, a.val ≤ r}
  have lifted (a : Set.Iic p) (ha : a ∈ F.carrier) : a.val ∈ H :=
    ⟨val _ (F.inside _ ha),a,ha,le_rfl⟩
  obtain ⟨a,ha⟩ := F.nonempty
  have hit : p ∈ H := ⟨hp,a,ha,a.property⟩
  refine ⟨⟨H,fun _ h => h.1,⟨p,hit⟩,?_,?_,?_⟩,hit⟩
  · rintro _ ⟨_,b,hb,h⟩ _ hy h'
    exact ⟨hy,b,hb,h.trans h'⟩
  · rintro _ ⟨_,b,hb,h⟩ _ ⟨_,c,hc',h'⟩
    obtain ⟨d,hd,l,r⟩ := F.directed b hb c hc'
    exact ⟨_,lifted d hd,le_trans (show d.val ≤ b.val from l) h,
      le_trans (show d.val ≤ c.val from r) h'⟩
  intro s hs hd
  obtain ⟨b,hb,u⟩ := F.meets _ (pre s hs) (fun i => by
    obtain ⟨x,hx,l⟩ := hd i.val
    exact ⟨⟨x,l.trans i.property⟩,hx,l⟩)
  exact ⟨_,lifted b hb,u⟩

def Covers (e : Presentation P B) := ∀ b, ⊥ < b → ∃ p, e.image p ≤ b

theorem covers_positive : Covers (positive B) := fun b h => ⟨⟨b,h⟩,le_rfl⟩

theorem covers_regular : Covers (regular P) := by
  intro b hb
  have ne : (roSet b).Nonempty := by
    by_contra h
    exact hb.not_ge fun x hx => (h ⟨x,hx⟩).elim
  obtain ⟨p,hp⟩ := ne
  exact ⟨p,(condition_le_iff _ _).mpr hp⟩

end IU1795.Forcing
end

import B2AxisImageRules
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}

theorem axisLevel.image (ι : Inclusion V N₀) :
    axisLevel N₀ (ι.j π) (ι.j κ) (ι.j γ) (ι.j ξ) (ι.j D₀) (ι.j D₁) (ι.j T) (ι.j U)
      (ι.j n) (ι.j x) (ι.j y) (ι.j W) ↔ axisLevel V π κ γ ξ D₀ D₁ T U n x y W := by
  constructor
  · rintro ⟨i,s,t,w,f,H,m,l,b,c,z⟩
    have r := (rank_nat ι).mp i
    obtain ⟨_,d,rfl⟩ := rank_old_map ι r m
    obtain ⟨_,e,rfl⟩ := rank_old_map ι r l
    have q := checked_map_return ι w
    refine ⟨r,(rank_subset ι).mp s,(rank_subset ι).mp t,q,_,_,d,e,(tape_image ι q d).mp b,
      (tape_image ι q e).mp c,?_⟩
    rcases z with ⟨a,h⟩|⟨u,a,h⟩
    · exact .inl ⟨(well_image ι d).mp a,(verticalStamp.image ι).mp h⟩
    rw [← ι.natural] at u
    exact .inr ⟨checked_map_return ι u,(stream_image ι d).mp a,(verticalStamp.image ι).mp h⟩
  rintro ⟨r,s,t,w,f,H,d,e,b,c,z⟩
  refine ⟨(rank_nat ι).mpr r,(rank_subset ι).mpr s,(rank_subset ι).mpr t,lift_map ι w,
    _,_,lift_map ι d,lift_map ι e,(tape_image ι w d).mpr b,(tape_image ι w e).mpr c,?_⟩
  rcases z with ⟨a,h⟩|⟨u,a,h⟩
  · exact .inl ⟨(well_image ι d).mpr a,(verticalStamp.image ι).mpr h⟩
  have m := lift_map ι u
  rw [ι.natural] at m
  exact .inr ⟨m,(stream_image ι d).mpr a,(verticalStamp.image ι).mpr h⟩

theorem axisTree.image (ι : Inclusion V N₀) (h : axisTree V π κ γ ξ D₀ D₁ T U Z) :
    axisTree N₀ (ι.j π) (ι.j κ) (ι.j γ) (ι.j ξ) (ι.j D₀) (ι.j D₁) (ι.j T) (ι.j U) (ι.j Z) := by
  intro z
  constructor
  · intro q
    obtain ⟨_,e,rfl⟩ := (ι.members _ _).mp q
    obtain ⟨_,_,_,_,rfl,t⟩ := (h _).mp e
    exact ⟨_,_,_,_,rank_tag ι,(axisLevel.image ι).mpr t⟩
  rintro ⟨n,a,b,w,rfl,t⟩
  have i := t.1
  rw [← ι.natural] at i
  obtain ⟨_,r,rfl⟩ := (ι.members _ _).mp i
  obtain ⟨_,_,rfl⟩ := old_word ι r t.2.1
  obtain ⟨_,_,rfl⟩ := old_word ι r t.2.2.1
  obtain ⟨_,_,rfl⟩ := rank_old_map ι r t.2.2.2.1
  rw [← rank_tag,ι.mem]
  exact h.entry.mpr ((axisLevel.image ι).mp t)

end IU13B2.Dyadic.InternalTree.Loom

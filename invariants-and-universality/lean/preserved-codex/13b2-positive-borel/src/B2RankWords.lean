import B2RankLift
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

theorem rank_words (ι : Inclusion V N₀) (w : words V F) :
    IU13B.ModelBT.Wadge.words N₀ (ι.j F) := by
  intro f
  rw [← ι.natural]
  constructor
  · intro m
    obtain ⟨s,a,rfl⟩ := (ι.members _ _).mp m
    obtain ⟨n,r,b⟩ := (w s).mp a
    exact ⟨_,(ι.mem _ _).mpr r,lift_map ι b⟩
  rintro ⟨n,r,m⟩
  obtain ⟨j,h,rfl⟩ := (ι.members _ _).mp r
  obtain ⟨k,v,rfl⟩ := rank_old_map ι h m
  exact (ι.mem _ _).mpr ((w _).mpr ⟨_,h,v⟩)

theorem rank_child (ι : Inclusion V N₀) :
    child N₀ N₀.omega (ι.j a) (ι.j b) ↔ child V V.omega a b := by
  rw [← ι.natural]
  constructor
  · rintro ⟨n,_,h,rfl,m,g,p⟩
    obtain ⟨j,k,rfl⟩ := (ι.members _ _).mp h
    rw [← ι.succ] at g
    exact ⟨_,_,k,rfl,checked_map_return ι m,checked_map_return ι g,(rank_subset ι).mp p⟩
  rintro ⟨n,_,h,rfl,m,g,p⟩
  exact ⟨_,_,(ι.mem _ _).mpr h,ι.succ _,lift_map ι m,lift_map ι g,(rank_subset ι).mpr p⟩

theorem sectionArrows.image (ι : Inclusion V N₀) (e : sectionArrows V F d J) :
    sectionArrows N₀ (ι.j F) (ι.j d) (ι.j J) := by
  intro i j m n
  rw [← ι.natural] at m n
  obtain ⟨u,s,rfl⟩ := (ι.members _ _).mp m
  obtain ⟨v,t,rfl⟩ := (ι.members _ _).mp n
  rw [ι.graph,e u v s t]
  constructor
  · rintro ⟨a,b,h,k,p,q,c⟩
    exact ⟨_,_,(ι.mem _ _).mpr h,(ι.mem _ _).mpr k,(ι.graph _ _ _).mpr p,
      (ι.graph _ _ _).mpr q,(rank_child ι).mpr c⟩
  rintro ⟨a,b,h,k,p,q,c⟩
  obtain ⟨_,r,rfl⟩ := (ι.members _ _).mp h
  obtain ⟨_,l,rfl⟩ := (ι.members _ _).mp k
  exact ⟨_,_,r,l,(ι.graph _ _ _).mp p,(ι.graph _ _ _).mp q,(rank_child ι).mp c⟩

end IU13B2.Dyadic.InternalTree.Loom

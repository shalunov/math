import B2RankLook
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

theorem rank_read (ι : Inclusion V N₀) (m : V.Map W n γ) (q : V.Map f n κ) :
    readLetters N₀ (ι.j A) (ι.j D) (ι.j W) (ι.j a) (ι.j f) ↔ readLetters V A D W a f := by
  constructor
  · intro h i k u e s
    obtain ⟨p,r⟩ := h _ _ _ ((ι.graph _ _ _).mpr e) ((ι.graph _ _ _).mpr s)
    rw [ι.mem,ι.mem] at p
    exact ⟨p,(ι.graph _ _ _).mp r⟩
  intro h i k u e s
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι m) e).1
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι m) e).2
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι q) s).2
  rw [ι.mem,ι.mem,ι.graph]
  exact h _ _ _ ((ι.graph _ _ _).mp e) ((ι.graph _ _ _).mp s)

theorem rank_one (ι : Inclusion V N₀) : ι.j V.one = N₀.one := by
  change ι.j (V.succ V.empty) = N₀.succ N₀.empty
  rw [ι.succ,ι.zero]

theorem rank_level (ι : Inclusion V N₀) : atLevel N₀ (ι.j π) (ι.j γ) (ι.j κ)
    (ι.j K) (ι.j J) (ι.j A) (ι.j D) (ι.j n) (ι.j x) (ι.j y) (ι.j W) ↔
    atLevel V π γ κ K J A D n x y W := by
  unfold atLevel
  rw [← ι.zero,← rank_one ι]
  constructor
  · rintro ⟨nh,s,t,wm,a,f,v,fm,c,p,q,l⟩
    have z := (rank_nat ι).mp nh
    obtain ⟨b,u,rfl⟩ := old_word ι z v
    obtain ⟨g,m,rfl⟩ := rank_old_map ι z fm
    have w := checked_map_return ι wm
    exact ⟨z,(rank_subset ι).mp s,(rank_subset ι).mp t,w,b,g,u,m,(rank_read ι w m).mp c,
      (rank_match ι).mp p,(rank_match ι).mp q,(rank_falls ι z m).mp l⟩
  rintro ⟨z,s,t,w,b,g,u,m,c,p,q,l⟩
  exact ⟨(rank_nat ι).mpr z,(rank_subset ι).mpr s,(rank_subset ι).mpr t,lift_map ι w,
    _,_,(rank_subset ι).mpr u,lift_map ι m,(rank_read ι w m).mpr c,
    (rank_match ι).mpr p,(rank_match ι).mpr q,(rank_falls ι z m).mpr l⟩

end IU13B2.Dyadic.InternalTree.Loom

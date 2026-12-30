import B2RankImages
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

theorem rank_stamp (ι : Inclusion V N₀) :
    rowStamp N₀ (ι.j K) (ι.j i) (ι.j m) (ι.j u) ↔ rowStamp V K i m u := by
  simp only [rowStamp,exists_eq_left,← ι.ordered,ι.graph]

theorem rank_visible (ι : Inclusion V N₀) (w : V.mem n V.omega) :
    visibleAt N₀ (ι.j K) (ι.j n) (ι.j a) (ι.j i) ↔ visibleAt V K n a i := by
  constructor
  · rintro ⟨m,u,h,q,r⟩
    obtain ⟨j,v,rfl⟩ := (ι.members _ _).mp h
    obtain ⟨b,_,rfl⟩ := old_word ι (V.omega_ord.1 _ w _ v) q.asSub
    exact ⟨_,_,v,(checked_slice ι).mp q,(rank_stamp ι).mp r⟩
  rintro ⟨m,u,h,q,r⟩
  exact ⟨_,_,(ι.mem _ _).mpr h,(checked_slice ι).mpr q,(rank_stamp ι).mpr r⟩

theorem rank_address (ι : Inclusion V N₀) :
    Address N₀ (ι.j π) (ι.j i) (ι.j j) (ι.j k) ↔ Address V π i j k := by
  rw [address_iff,address_iff,← ι.ordered,ι.graph]

theorem rank_match (ι : Inclusion V N₀) :
    matchWindow N₀ (ι.j π) (ι.j i) (ι.j n) (ι.j x) (ι.j a) ↔ matchWindow V π i n x a := by
  constructor
  · intro h j k d q e
    rw [← ι.mem,← ι.mem k a]
    exact h _ _ ((ι.mem _ _).mpr d) ((ι.mem _ _).mpr q) ((rank_address ι).mpr e)
  intro h j k d q e
  obtain ⟨j₀,u,rfl⟩ := (ι.members _ _).mp d
  obtain ⟨k₀,v,rfl⟩ := (ι.members _ _).mp q
  rw [ι.mem,ι.mem]
  exact h _ _ u v ((rank_address ι).mp e)

theorem rank_falls (ι : Inclusion V N₀) (w : V.mem n V.omega) (m : V.Map f n κ) :
    rankWindow N₀ (ι.j J) (ι.j K) (ι.j n) (ι.j a) (ι.j f) ↔ rankWindow V J K n a f := by
  constructor
  · intro h i j u v p q e t g b c
    exact (ι.mem _ _).mp (h _ _ _ _ ((ι.mem _ _).mpr p) ((ι.mem _ _).mpr q)
      ((rank_visible ι w).mpr e) ((rank_visible ι w).mpr t)
      ((ι.graph _ _ _).mpr g) ((ι.graph _ _ _).mpr b) ((ι.graph _ _ _).mpr c))
  intro h i j u v p q e t g b c
  obtain ⟨_,r,rfl⟩ := (ι.members _ _).mp p
  obtain ⟨_,s,rfl⟩ := (ι.members _ _).mp q
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι m) b).2
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι m) c).2
  exact (ι.mem _ _).mpr (h _ _ _ _ r s ((rank_visible ι w).mp e) ((rank_visible ι w).mp t)
    ((ι.graph _ _ _).mp g) ((ι.graph _ _ _).mp b) ((ι.graph _ _ _).mp c))

end IU13B2.Dyadic.InternalTree.Loom

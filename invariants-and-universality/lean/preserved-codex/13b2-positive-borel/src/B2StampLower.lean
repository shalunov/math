import B2RankWords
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

theorem recordedStems.down (c : recordedStems V F d Y Q K)
    (w : words V F) (m : V.Map d F V.omega) (l : V.InjOn d F)
    (p : V.mem a F) (q : V.mem b F) (s : V.sub a b) (g : V.atPair d a i)
    (t : V.atPair d b j) (e : rowStamp V K j n u) :
    ∃ k v, V.mem k V.omega ∧ V.sub k n ∧ takeBits V u k v ∧ rowStamp V K i k v := by
  obtain ⟨_,z,x,f,zm,zf,zd,xr,h,fy,bf,rel⟩ := (c _ _ _).mp e
  obtain rfl := l _ _ q zf ((map_at m t).trans (map_at m zd).symm)
  obtain ⟨k,r,am⟩ := (w a).mp p
  have sub : V.sub k n := fun i a₀ =>
    (pair_domain zm (show V.atPair b i (V.app a i) from s _ (am.2 _ a₀).2)).1
  obtain ⟨v,dv⟩ := observe_prefix V x k
  exact ⟨k,v,r,sub,(h.lower sub).mpr dv,(c _ _ _).mpr
    ⟨r,a,x,f,am,p,g,xr,dv,fy,fun _ i => bf _ (s _ i),rel⟩⟩

end IU13B2.Dyadic.InternalTree.Loom

import B2RankPath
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

theorem matchWindow.expand (h : matchWindow V π i n b c)
    (u : takeBits V x n b) (v : takeBits V a n c) : matchWindow V π i n x a :=
  fun _ _ j k e => (u.within j).symm.trans ((h _ _ j k e).trans (v.within k))

theorem visibleAt.truncate (h : visibleAt V K n a i)
    (t : takeBits V a n b) (w : V.mem n V.omega) : visibleAt V K n b i := by
  obtain ⟨m,u,v,s,e⟩ := h
  exact ⟨m,u,v,(t.lower (V.omega_ord.2.1 _ w _ v)).mpr s,e⟩

theorem ordinalProjection.decode (h : ordinalProjection V γ T x y)
    (b : letterBank V γ κ A D) (r : rankTree V π γ κ K J A D T) :
    ∃ a f, real V a ∧ V.Map f V.omega κ ∧ ∀ n, V.mem n V.omega →
      matchWindow V π V.empty n x a ∧ matchWindow V π V.one n y a ∧ rankWindow V J K n a f := by
  obtain ⟨H,hm,z⟩ := h
  obtain ⟨a,f,ar,fm,c⟩ := b.decode hm
  refine ⟨a,f,(V.laws.power_spec _ _).mpr ar,fm,fun n hn => ?_⟩
  obtain ⟨W,wm,wh,u,v,_,_,_,ux,vy,rfl,rfl,rfl,e⟩ := z n hn
  obtain ⟨_,_,_,_,t,g,ts,gm,p,m,l,k⟩ := r.entry.mp e
  have stable (i) (s : V.mem i n) := readLetters.stable b c p hm fm wm gm
    (V.omega_ord.1 _ hn _ s) s (map_at hm (show V.atPair H i (V.app W i) from wh _ (wm.2 _ s).2))
  have cut : takeBits V a n t := by
    intro i
    exact ⟨fun q => ⟨ts _ q,(stable _ (ts _ q)).1.mpr q⟩,
      fun ⟨s,q⟩ => (stable _ s).1.mp q⟩
  refine ⟨m.expand ux cut,l.expand vy cut,?_⟩
  intro i j a₁ a₂ s t₁ h₁ h₂ d q₁ q₂
  rw [← map_at fm q₁,← map_at fm q₂,(stable i s).2,(stable j t₁).2]
  exact k _ _ _ _ s t₁ (h₁.truncate cut hn) (h₂.truncate cut hn) d (gm.2 _ s).2 (gm.2 _ t₁).2

end IU13B2.Dyadic.InternalTree.Loom

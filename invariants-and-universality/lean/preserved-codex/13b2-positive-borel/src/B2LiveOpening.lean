import B2LiveLower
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

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}

theorem blankWord (V : ZFCModel.{0}) (ξ : V.obj) : V.Map V.empty V.empty ξ :=
  ⟨fun _ h => (V.laws.empty_spec _ h).elim,fun _ h => (V.laws.empty_spec _ h).elim⟩

theorem descentBook.rootReply
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Inaccessible V δ)
    (y : moveTag V m κ p V.empty V.empty N)
    (z : V.atPair K (V.ordered V.empty m) j) (b₁ : V.mem V.omega κ) :
    ∃ Y, V.atPair Q m (V.ordered V.omega Y) ∧
      V.atPair L (V.ordered V.empty (V.ordered V.omega Y)) (V.succ τ) := by
  have t := ord_mem p₀.clock.1 p₀.room
  have sj := p₀.clock.1.1 _ p₀.room _ (t.1 _ (at_top _ _) _ (at_top _ _))
  obtain ⟨Y,g,u⟩ := h.writeReply p₀ l V.laws.infinity.1.1 (blankWord V ξ) l.2.1
    (below_top sj) (at_top _ _)
  have a₁ := ((h.upper _ _ _).mp z).2.1
  refine ⟨Y,(h.rule.2 _ _ a₁ g).mpr ⟨⟨_,_,_,_,y,rfl,b₁⟩,?_⟩,u⟩
  rintro f _ _ α _ rfl rfl _ s _
  obtain ⟨_,_,_,_,κ',p',n,v,N',e,_,a,r⟩ := (h.upper _ _ _).mp s
  have eq := (y.inj (κ := κ) (μ := κ') (q := p') (i := n) (u := v) (T := N') e).2.2.1
  have g₁ : f = V.empty := by
    subst n
    exact V.map_ext a (blankWord V ξ) (fun x w => (V.laws.empty_spec x w).elim)
  rw [r eq.symm,g₁]
  exact ⟨_,_,_,u,rfl,rfl,p₀.room⟩


end IU13B2.Dyadic.InternalTree.Loom

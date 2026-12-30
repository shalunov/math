import B2LiveOpening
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

theorem noPrefixOfZero (h : V.sub v V.empty) : v = V.empty :=
  V.laws.ext _ _ (fun x => ⟨h x,fun e => (V.laws.empty_spec _ e).elim⟩)

theorem descentBook.rootSupply
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Woodin V δ) (s₀ : entrySymbol G c) (q : cofinalSystems a₀ d)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (w : wordAt a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy) a₀.ext.empty ww)
    (e₀ : a₀.ext.mem oo a₀.ext.omega) :
    ∃ e m Y, a₀.ext.mem e a₀.ext.omega ∧ a₀.ext.mem oo e ∧
      (∀ i, a₀.ext.mem i e → a₀.ext.mem (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F i))
        (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F e))) ∧
      a₀.ext.app a₀.F e = a₀.emb.j m ∧ rootOffer G a₀ d c X τ W A₀ j K (a₀.emb.j m) ∧
      V.atPair Q m (V.ordered V.omega Y) ∧
      V.atPair L (V.ordered V.empty (V.ordered V.omega Y)) (V.succ τ) := by
  have r := ((sectionLevels.read _ _ _ _).2 _ w.1 _).mp w.2.1
  obtain ⟨n,u,v,f,t,k,_⟩ := p₀.nodes l.1 s₀ q p₀.clock.1 p₀.clock.2 _ _ _ _ w.1 w.2.2 r
  have hn := a₀.emb.inj _ _ (t.2.2.2.2.1.trans a₀.emb.zero.symm)
  have hf := a₀.emb.inj _ _ (t.2.2.2.2.2.1.trans ((rootWord.empty w).trans a₀.emb.zero.symm))
  subst n f
  have hu := noPrefixOfZero t.2.2.1
  have hv := noPrefixOfZero t.2.2.2.1
  subst u v
  obtain ⟨e,κ,N,y,hit,z⟩ := t.record l s₀ d₀ k p₀.1.woodin p₀.1.rank p₀.1.lower
    V.laws.infinity.1.1 e₀
  have g := h.admit (at_top _ _) p₀.clock.2 (fun _ => rfl) t.1 t.2.1 hit z
  obtain ⟨Y,a,c₁⟩ := h.rootReply p₀ l.1 (κ := κ) (p := V.empty) (N := N)
    rfl g z.upperWidth.2
  refine ⟨e,_,Y,hit.1,y,?_,hit.2.1,⟨κ,N,V.empty,rfl,g,z⟩,a,c₁⟩
  rw [hit.2.2.1]
  exact hit.2.2.2


end IU13B2.Dyadic.InternalTree.Loom

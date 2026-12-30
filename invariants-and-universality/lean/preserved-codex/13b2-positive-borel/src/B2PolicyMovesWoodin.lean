import B2PolicyMovesRestriction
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
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {g₀ M₀ : V.obj} {r₀' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H η)}
theorem rootedAction.fixesWoodin
    (a : rootedAction r₀' X T i) (r : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (l : Woodin V δ) (u : ampleCarrier V δ a₀.H X) (s : stageTower V X)
    (z : Inaccessible V ℓ) (h : V.mem δ X) : V.app i δ = δ := by
  have v := a₀.levelsOk
  have o := l.1.1.1
  obtain ⟨σ,b,d,y,x,_⟩ := a₀.highRank l (column_level v r.small) r₀'.issuer.ellδ
  obtain ⟨t,k⟩ := r₀'.enlarge x (column_level v d) (v.trans o (below_top d))
  obtain ⟨L,q,c,_⟩ := a.restrict u s z y d b k
  obtain ⟨H₁,v₁⟩ := v.restrict o d
  have e := v.agree v₁ o (below_top d) (at_top _ _)
  have m := t.calibration b v₁ e y
  have low := v.trans o (at_top _ _) _ (column_level v d) _ m.bridge.small
  have w : rowQuotient V σ H₁ (V.app a₀.H σ) t.T X T t.f t.I t.K t.Z t.V₀ t.E₁ t.E₂ L q ℓ :=
    ⟨b,v₁,e,u.stocks _ low,m.labels,fun _ x => by
      obtain ⟨n,w,g⟩ := (m.tuples _).mp x
      exact ⟨_,_,w,g⟩,m.bridge,c.classes.classes,c.target,c.classes.map,
      c.classes.onto,c.classes.read⟩
  apply V.laws.ext
  intro x
  refine ⟨?_,c.arrow.ordinal_sub_image c.trans c.target h o x⟩
  intro hit
  obtain ⟨β,t₁,t₂⟩ := w.cofinalAt c.arrow.1 c.classes.diagonal l.1.2.2.1 h
    (rank_member_small l.1 v low) hit
  exact o.1 _ (a.lower r l u s z t₁) _ t₂

end IU13B2.Dyadic.InternalTree.Loom

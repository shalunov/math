import B2PatternSets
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


theorem fixedFrame.localSection
    (p₀ : fixedFrame V L I J U F)
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L V.empty = V.app H κ)
    (a : Inaccessible V η) (y : V.mem η κ)
    (r₀ : risingStock V W) (cg : Count V G₁)
    (edges : ∀ k m j, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
      StageArrow V J k (V.succ m) j → ∃ C B N μ ℓ J' K ξ E,
      internalIssuer V L W G₁ k m j C B N μ ℓ J' K ξ E)
    (hc : V.mem γ η) (tr : levelTree V γ T)
    (u : adjacentLabels V L I J X W₁ d)
    (off : ∀ n, V.mem n V.omega → ¬ V.mem n X → V.Ordinal (V.app W₁ n))
    (small : ¬ V.mem V.empty X → V.mem (V.app W₁ V.empty) η)
    (yes : ∀ n g, V.mem n V.omega → StageArrow V J V.empty n g → V.mem n X →
      V.mem (V.app W₁ n) (V.app g (V.app T (V.app d n))))
    (m : V.Map T V.omega D) : copiedSection V (internalRequests V) γ T := by
  obtain ⟨Y,l⟩ := v.restrict h.1.1 y
  have e := v.agree l h.1.1 (below_top y) (at_top _ _)
  obtain ⟨Z,R,r,z,b,t⟩ := tr.smallNodes a l hc
  have inside : V.sub (V.app Y η) (V.app L V.empty) := by
    rw [← e,x]
    exact v.mono h.1.1 (at_top _ _) y
  have s₁ : labelBound V (V.app H η) T R X W₁ d := by
    rw [e]
    exact ⟨fun c => l.ordinals a.1.1 (at_top _ _) _ (small c),
      fun _ q _ => (t _ (u.sizes.2 _ q).1).2,b⟩
  have s₂ := u.realize p₀ off (T:=T) (fun _ _ nw ar w =>
    ⟨inside _ (t _ (u.sizes.2 _ nw).1).2,yes _ _ nw ar w⟩)
    (inside _ z) (inside _ b) (fun _ iw => (t _ iw).1) r
  exact p₀.readSection h v x a y r₀ cg edges s₂ s₁ m r tr

end IU13B2.Dyadic.InternalTree.Loom

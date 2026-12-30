import B2OwnedDown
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


variable {S₀ : returnData V}

theorem ownedBridge.ranked
    (a : ownedBridge V X A k w S₀)
    (p : upperPath V D X j δ W) (c : chartLists V X)
    (l : V.mem w X) (ed : V.mem η δ) (x : widthGuard V X V.omega η)
    (u : V.mem A X) (v : stageLevel V X η A) :
    ∃ L R α r B q, rankedRoster V X S₀.I S₀.K S₀.E S₀.F L R α r B q := by
  obtain ⟨L,h⟩ := subtreeRoster.build V X S₀.I S₀.K S₀.E
  obtain ⟨Z,d⟩ := subtreeDown.build V S₀.F L
  have nb := a.founded p c l ed x u v h d
  obtain ⟨R,e⟩ := V.relate L L (V.env Z)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  change V.Rel L L R (fun x y => V.atPair Z y x) at e
  have wf : InternallyWellFounded V L R := by
    intro B b z
    obtain ⟨y,m,n⟩ := InternalTree.minimum nb b z
    exact ⟨_,m,fun _ t u => n _ t ((e.2 _ _ (b _ t) (b _ m)).mp u)⟩
  obtain ⟨B,q,m,n⟩ := actual_internal_collapse_total wf
  obtain ⟨θ,g,o,t,s'⟩ := ranked_attempt_tree (M:=V) (R:=L) (μ:=R) (by
    rintro ⟨b,b₁,b₂⟩
    exact nb ⟨b,b₁,fun _ j => (e.2 _ _ (b₁.2 _ (V.laws.infinity.1.2 _ j)).1
      (b₁.2 _ j).1).mp (b₂ _ j)⟩)
  obtain ⟨α,r,i₁,i₂,i₃,z⟩ := fixedCompress o t
  exact ⟨_,_,_,_,_,_,h,⟨e.1,fun x y i j' =>
    (e.2 _ _ i j').trans (d.2 _ _ j' i)⟩,i₁,i₂,i₃,
    fun _ _ v w y => z _ _ v w (s' _ _ v w y),wf,m,n⟩

end IU13B2.Dyadic.InternalTree.Loom

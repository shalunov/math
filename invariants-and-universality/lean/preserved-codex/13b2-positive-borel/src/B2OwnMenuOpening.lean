import B2OwnMenuMove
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {X₁ j₁ i₁ B' f₁ p₂ k₂ n₂ u₂ v₂ N₂ m₂ : V.obj}


theorem storedCut.smallFromImage (p : storedCut V D T i δ H κ ρ) (l : V.mem μ δ)
    (h : V.mem (V.app i ρ) μ) : V.mem ρ μ := by
  have v := p.path
  have o := v.root.large.1.1
  have m := v.source _ v.height _ p.small
  have s := v.arrow.ordinal_sub_image v.source v.target m p.large.1.1
  rcases o.2.2 _ _ p.small (o.1 _ l _ h) with e|e|e
  · rwa [e]
  · exact (ord_mem o l).1 _ h _ e
  exact (IU16410.not_self V _ (s _ e)).elim

theorem roundData.startFromList (a : roundData G a₀ D κ c Z₂ q Z₀ G₁ W₁ Z₁ d X₁ ξ γ H A' j₁ i₁ τ W A₀ B₀ β B' K L Q)
    (p : storedCut V D T i δ a₀.H κ ρ)
    (h : letterMenu G a₀ c q Z₀ ρ K L j₁ S₁ S₂)
    (b : V.mem S₁ D) (hit : V.mem m (V.app i S₁))
    (tag : moveTag V m μ p₂ k₂ v₂ N) (lt : V.mem θ μ) :
    p₂ = V.empty ∧ k₂ = V.empty ∧ v₂ = V.empty ∧
    ∃ w ν Y B f k, V.mem θ w ∧ V.mem (V.app f μ) δ ∧
      widthStep V T T B f w (fun _ => True) ∧
      storedCut V D B k δ a₀.H κ ρ ∧
      (∀ x, V.mem x D → V.app k x = V.app f (V.app i x)) ∧
      V.atPair (V.app k Q) (V.app f m) (V.ordered ν Y) ∧
      heldReply V D B δ a₀.H κ ρ L j₁ W₁ Z₁ (V.app f μ) T i V.empty ν Y w ∧
      savesReplies V D T B δ a₀.H κ ρ L j₁ W₁ Z₁ θ f μ := by
  obtain ⟨μ',md,low,N',_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,test,act⟩ :=
    a.starts p h b m hit
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ :=
    tag.inj (μ:=μ') (q:=V.empty) (i:=V.empty) (u:=V.empty) (T:=N') rfl
  exact ⟨rfl,rfl,rfl,a.root p lt md (p.smallFromImage md low) rfl test act⟩

end IU13B2.Dyadic.InternalTree.Loom

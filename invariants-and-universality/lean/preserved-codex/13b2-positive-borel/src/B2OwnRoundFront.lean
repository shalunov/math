import B2OwnRoundCompose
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


variable {X₁ j₁ i₁ B' f₁ p₂ k₂ n₂ u₂ v₂ N₂ m₂ : V.obj}


theorem roundData.issueFront (a : roundData G a₀ D κ c Z₂ q Z₀ G₁ W₁ Z₁ d X₁ ξ γ H A' j₁ i₁ τ W A₀ B₀ β B' K L Q)
    (p : storedCut V D T i δ a₀.H κ ρ) (p' : storedCut V D X j δ a₀.H κ ρ)
    (same : sharedRank V X T ℓ) (b : Inaccessible V ℓ) (ld : V.mem ℓ δ) (bound : V.mem θ δ)
    (record : oddRecord V X j L j₁ f₁ μ Y W₁ Z₁ ℓ) (low : V.mem ρ μ)
    (pr : proposedWord V T (readKit G) c m₂ ν p₂ k₂ n₂ u₂ v₂ N₂)
    (old : V.atPair (V.app i L) (V.ordered Z' (V.ordered μ Y)) α)
    (fw : V.sub Z' R') (tag : V.atPair (V.app i K) (V.ordered R' m₂) α) :
    ∃ w B f k, V.mem ℓ w ∧ V.mem θ w ∧ V.mem ν w ∧ V.mem w δ ∧ Inaccessible V w ∧
      widthStep V X T B f w (fun η => V.mem η ℓ) ∧ sharedRank V T B w ∧
      (∀ x, V.mem x μ → V.app f x = x) ∧ V.sub w (V.app f μ) ∧
      V.mem (V.app f μ) δ ∧ storedCut V D B k δ a₀.H κ ρ ∧
      (∀ x, V.mem x D → V.app k x = V.app f (V.app j x)) ∧
      letterSpace V T ν N₂ m₂ w ∧
      reachedWord V B (V.app k X₁) (V.app k ξ) (V.app k K) (V.app f f₁) (V.app k j₁) m₂ k₂ u₂ v₂ := by
  obtain ⟨entry,saved,η,A,el,me,he,ax,u,iy,_⟩ := record
  have l := a.large
  have s := a.codes
  have md := l.1.1.1.1 _ ld _ (b.1.1.1 _ el _ me)
  have o := ord_mem l.1.1.1 md
  have km := o.1 _ low _ p.below
  obtain ⟨χ,cd,z,_,cell,_⟩ := p.localRequest s.large a.book l s.entry s.upper s.forwardTest
    s.upperArgs s.upperSmall s.upperMap a.tags a.rows md km saved pr old fw tag
  obtain ⟨σ,ts,_,_,sd,hs,place⟩ := p.path.reserveLetter l cell.2.1 cell.2.2 cd bound
  obtain ⟨w,B,f,k,lw,sw,nw,wd,hw,step,shared,fix,sub,edge,toB,eq,read⟩ :=
    p.readChild (r:=fun z => V.mem z ℓ) p' a.book a.charts l same b ld el (widthGuard.down he X)
      ax u me iy el s.large km sd s.entry s.upper.restrict a.x a.y a.tags a.j a.rows
      s.upper s.forwardTest s.upperArgs s.upperSmall s.upperMap saved a.tree entry pr old fw tag
  exact ⟨w,B,f,k,lw,hw.1.1.1 _ sw _ ts,nw,wd,hw,step,shared,fix,sub,edge,
    p'.withRoot toB step.arrow eq low o fix,eq,place.raise hw.1.1 sw,read⟩

end IU13B2.Dyadic.InternalTree.Loom

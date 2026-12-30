import B2OwnReplyMoved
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



variable {B' X₁ j₁ i₁ : V.obj}

/-- The image of the actual upper move admits the reply under the original Q.
The request is through the *current* odd model, the arrow departs the previous even model. -/
theorem storedCut.returnToEven {r : V.obj → Prop}
    (p : upperPath V D T i δ a₀.H) (p' : storedCut V D X j δ a₀.H κ ρ)
    (c : chartLists V D) (l : Woodin V δ)
    (same : sharedRank V X T ℓ) (b : Inaccessible V ℓ) (ld : V.mem ℓ δ) (el : V.mem η ℓ)
    (x : widthGuard V X V.omega η) (ax : V.mem A X) (u : stageLevel V X η A)
    (req : stretches V T δ V.omega μ N Z₂ χ z)
    (me : V.mem μ η) (iy : V.mem N A)
    (lw : V.mem ℓ w) (wd : V.mem w δ) (cw : V.mem χ w) (hw : Inaccessible V w)
    (ok : r η) (s : Inaccessible V κ) (low : V.mem ρ μ)
    (sym : lowerSymbol G Z₂) (qd : V.mem Q D)
    (book : firstBook G a₀ X₁ ξ γ H A' j₁ i₁ τ W A₀ B₀ β B' K L Q)
    (tag : m = V.ordered μ (V.ordered y N)) (mr : V.mem m A)
    (letter : lowerRequest V T (readKit G) ν Y χ z) :
    ∃ B f k, widthStep V X T B f w r ∧ sharedRank V T B w ∧
      (∀ x, V.mem x μ → V.app f x = x) ∧ V.sub w (V.app f μ) ∧
      storedCut V D B k δ a₀.H κ ρ ∧
      (∀ x, V.mem x D → V.app k x = V.app f (V.app j x)) ∧
      V.atPair (V.app k Q) (V.app f m) (V.ordered ν Y) := by
  obtain ⟨B,f,k,h,g,q,t,edge,v,_,eq,_⟩ :=
    p.laterStep p'.path c l same b ld el x ax u req me iy lw wd cw hw ok
  have ed := l.1.1.1.1 _ ld _ el
  have md := l.1.1.1.1 _ ed _ me
  obtain ⟨u',e,a,_⟩ := p'.advance h.arrow v.target v.closed
    (fun _ z => q _ ((ord_mem l.1.1.1 md).1 _ low _ z)) (q _ low) eq
  have law := a.answerLaw s book sym qd
  have wt := p.target _ (show V.mem δ T from p.fixed ▸ (p.arrow.1.2 _ p.height).1) _ wd
  have wb := v.target _ (show V.mem δ B from v.fixed ▸ (v.arrow.1.2 _ v.height).1) _ wd
  have next := letter.across g v.tower.1 p.tower.2 v.tower.2 hw.1.1 wt wb
    (widthGuard.down hw T) (widthGuard.down hw B) p.target v.target cw
  have dx : V.mem δ X := p'.path.fixed ▸ (p'.path.arrow.1.2 _ p'.path.height).1
  exact ⟨_,_,_,h,g,q,t,a,e,law.moved (c.moved v.target v.arrow) dx l.1.1.1 ax u mr tag ed md
    p'.path.target h.arrow eq (t _ cw) next edge⟩


end IU13B2.Dyadic.InternalTree.Loom

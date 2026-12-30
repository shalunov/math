import B2OwnStepKit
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


variable {m₂ p₂ k₂ n₂ u₂ v₂ N₂ X₁ f₁ j₁ c₁ : V.obj}
theorem upperPath.readLater {r : V.obj → Prop}
    (p : upperPath V D T i δ a₀.H) (p' : upperPath V D X j δ a₀.H)
    (c : chartLists V D) (l : Woodin V δ)
    (same : sharedRank V X T ℓ) (b : Inaccessible V ℓ) (ld : V.mem ℓ δ) (el : V.mem η ℓ)
    (x : widthGuard V X V.omega η) (m : V.mem A X) (u : stageLevel V X η A)
    (req : stretches V T δ V.omega μ Y Z₂ χ z)
    (me : V.mem μ η) (iy : V.mem Y A)
    (lw : V.mem ℓ w) (wd : V.mem w δ) (cw : V.mem χ w) (hw : Inaccessible V w)
    (ok : r η)
    (kit : Inaccessible V κ) (km : V.mem κ μ) (stk : V.mem (V.app a₀.H κ) X)
    (sym : entrySymbol G c₁) (test : nextSymbol G Z₂)
    (xd : V.mem X₁ D) (yd : V.mem ξ D) (kd : V.mem K D) (jd : V.mem j₁ D)
    (fx : V.mem f₁ X)
    (rule : resumesAt V X (readKit G) (V.app j X₁) (V.app j ξ) (V.app j K) f₁ (V.app j j₁) μ Y c₁ Z₂)
    (letter : letterRequest V T (readKit G) c₁ m₂ ν p₂ k₂ n₂ u₂ v₂ N₂ χ z) :
    ∃ B f k, widthStep V X T B f w r ∧ sharedRank V T B w ∧
      (∀ x, V.mem x μ → V.app f x = x) ∧ V.sub w (V.app f μ) ∧
      V.mem (V.app f μ) δ ∧ upperPath V D B k δ a₀.H ∧
      (∀ x, V.mem x D → V.app k x = V.app f (V.app j x)) ∧
      reachedWord V B (V.app k X₁) (V.app k ξ) (V.app k K) (V.app f f₁) (V.app k j₁) m₂ k₂ u₂ v₂ := by
  obtain ⟨B,f,k,h,g,q,y,edge,v,s,_,bound⟩ := p.laterStep p' c l same b ld el x m u req me iy lw wd cw hw ok
  have o := l.1.1.1
  have md := o.1 _ ld _ (b.1.1.1 _ el _ me)
  have kd₀ := o.1 _ md _ km
  obtain ⟨R,v₀⟩ := a₀.levelsOk.restrict o kd₀
  have eq := a₀.levelsOk.agree v₀ o (below_top kd₀) (at_top _ _)
  have fix := p'.fixedLower kd₀ kit stk h.arrow v.target (fun _ a => q _ ((ord_mem o md).1 _ km _ a))
  have sub := p'.target _ stk
  rw [eq] at fix sub
  have wt := p.target _ (show V.mem δ T from p.fixed ▸ (p.arrow.1.2 _ p.height).1) _ wd
  have wb := v.target _ (show V.mem δ B from v.fixed ▸ (v.arrow.1.2 _ v.height).1) _ wd
  have next := letter.across g v.tower.1 p.tower.2 v.tower.2 hw.1.1 wt wb
    (widthGuard.down hw T) (widthGuard.down hw B) p.target v.target cw
  have mx := p'.target _ (show V.mem δ X from p'.fixed ▸ (p'.arrow.1.2 _ p'.height).1) _ md
  refine ⟨_,_,_,h,g,q,y,bound _ md,v,s,?_⟩
  rw [s _ xd,s _ yd,s _ kd,s _ jd]
  exact rule.throughInitial h.arrow p'.target v.target kit v₀ sub fix sym test
    (p'.arrow.1.2 _ xd).1 (p'.arrow.1.2 _ yd).1 (p'.arrow.1.2 _ kd).1 fx
    (p'.arrow.1.2 _ jd).1 mx (p'.target _ m _ iy) next edge (y _ cw)


end IU13B2.Dyadic.InternalTree.Loom

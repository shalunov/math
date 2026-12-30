import B2OwnStepNodes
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


/-- The next nonlinear transition acts on the original predecessor X, reads
the current T's requested edge, and sends the root by the original path through X. -/
theorem upperPath.laterStep {r : V.obj → Prop}
    (p : upperPath V D T i δ a₀.H) (p' : upperPath V D X j δ a₀.H)
    (c : chartLists V D) (l : Woodin V δ)
    (same : sharedRank V X T ℓ) (b : Inaccessible V ℓ) (ld : V.mem ℓ δ) (el : V.mem η ℓ)
    (x : widthGuard V X V.omega η) (m : V.mem A X) (u : stageLevel V X η A)
    (req : stretches V T δ V.omega μ Y Z₂ χ z)
    (me : V.mem μ η) (iy : V.mem Y A)
    (lw : V.mem ℓ w) (wd : V.mem w δ) (cw : V.mem χ w) (hw : Inaccessible V w)
    (ok : r η) :
    ∃ B f k, widthStep V X T B f w r ∧ sharedRank V T B w ∧
      (∀ x, V.mem x μ → V.app f x = x) ∧ V.sub w (V.app f μ) ∧
      V.atPair (V.app f Y) Z₂ z ∧ upperPath V D B k δ a₀.H ∧
      (∀ x, V.mem x D → V.app k x = V.app f (V.app j x)) ∧
      V.app f δ = δ ∧ ∀ x, V.mem x δ → V.mem (V.app f x) δ := by
  obtain ⟨σ,h,s,h',S,t,e,B,L,q,f,y,d,a,z',b₁,b₂,b₃,g⟩ :=
    p.widerIssuer p' c l same b ld el x m u req me iy lw wd cw hw
  have dx : V.mem δ X := p'.fixed ▸ (p'.arrow.1.2 _ p'.height).1
  have step : widthStep V X T B f w r := by
    obtain ⟨C,w₁,w₂,r₁,r₂⟩ := g
    have t₀ := t.placed
    refine ⟨μ,η,S.I,S.K,S.E,S.F,L,q,A,S.B,S.f,S.L,S.q,C,?_,b₃,t.stock,t.cover,m,
      p'.target _ dx _ (l.1.1.1.1 _ ld _ el),u,ord_mem b.1.1 el,x,me,ok,t₀.1,t₀.2.1,
      t₀.2.2.1,t₀.2.2.2,hw.1.1,widthGuard.down hw T,w₁,r₁,w₂,r₂⟩
    exact ⟨p'.target,y.target,a,b₁.span,z',b₁.labels,y.bridge.tuples,
      hw.1.1.1 _ lw _ (b.1.1.1 _ el _ me)⟩
  obtain ⟨k,v,z₁⟩ := p'.followWidth p c wd step
  exact ⟨_,_,_,step,g,b₂,b₁.jump,by rwa [y.diagonalAgree d iy],v,z₁,
    step.keepsBySpan p'.root.large p'.root.base wd dx⟩


end IU13B2.Dyadic.InternalTree.Loom

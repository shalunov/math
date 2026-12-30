import B2SpanBoundCut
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


theorem stageLevel.stockOmega
    (t : stageLevel V Q ℓ A) (c : chartSmall V Q) (s : V.isTrans Q)
    (m : V.mem A Q) (l : V.mem ℓ Q)
    (o : V.Ordinal ℓ) (w : widthGuard V Q V.omega ℓ)
    (u : ∀ z, V.mem z I → ∃ n, V.mem n V.omega ∧ V.Map z n ℓ) :
    V.sub I A ∧ V.mem V.empty A ∧ omegaRosterClosed V A := by
  have a := t.countable w.regular o w.1 s l m c
  have y := t.ordinalSub o s l
  have f : V.sub V.omega A := fun _ z => y _ (o.1 _ w.1 _ z)
  refine ⟨?_,f _ V.laws.infinity.1.1,fun _ h => a.map (V.refl_bound _) f h (fun _ k => k)⟩
  intro z e
  obtain ⟨n,p,g⟩ := u _ e
  exact a.map (sub_bound (V.omega_ord.1 _ p)) (fun _ h => f _ (V.omega_ord.1 _ p _ h)) g y

theorem cutStep.closedTarget {r : V.obj → Prop}
    (step : cutStep V X Q T i ℓ r) (s : V.isTrans Q) (c : chartSmall V Q)
    (h : chartLists V X) (d : omegaRosterClosed V X) :
    omegaRosterClosed V T := by
  obtain ⟨_,_,I,_,_,_,_,_,_,_,_,_,_,_,_,C,t,_,_,_,_,_,_,_,_,_,_,_,l,_,o,w,
    m,a,n,_⟩ := step
  obtain ⟨ib,eb,cb⟩ := a.stockOmega (I:=I) c s m l o w (by
    intro z e
    obtain ⟨j,x,y⟩ := ((t.owns.labels _).mp e).1
    exact ⟨_,x,y.map⟩)
  exact h.spanClosed d t.arrow t.target t.span ib eb n cb

end IU13B2.Dyadic.InternalTree.Loom

import B2PaddedCarrier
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


variable {a₂ : localMove V δ W H κ ℓ θ R Y j Q}

theorem fixedSlice.paddedStep (s : fixedSlice a₁ a₂)
    (h : Inaccessible V σ) (v : levels V σ H') (e : A = V.app H' σ)
    (o : Inaccessible V η) (u : levels V η W') (q : Q = V.app W' η)
    (m : V.mem κ η) (b : V.mem η σ) (l : V.mem ℓ σ) (z : Inaccessible V ℓ) :
    cutStep V A A a₁.T a₁.f ℓ (fun _ => True) := by
  have g := a₁.ownedCarrier h v e l
  have t := s.issuedCut h v e o u q m
  have y := a₁.subtreeLow h v e l
  have r := y.readings h v e
  subst A Q
  have br := t.bridge g o u rfl m a₁.edge.table a₁.edge.table₂ r.1 r.2
    (a₁.labelImage y.crit (chartBase.rank h v) y.tuples)
  have k : lowCopy V (V.app W' η) a₂.T a₂.f κ ℓ a₁.I a₁.K a₁.Z a₁.V₀ a₁.E₁ a₁.E₂ a₂.W₀ a₂.q :=
    ⟨g.owns.less,z.1.1,g.owns.labels,g.owns.tuples,br,t.classes,t.fixes,t.jump,t.span⟩
  have i := k.mounted o u rfl g.owns (scaleCodes.rank h v) (hasDiagonal.rank h v) s.inside
  obtain ⟨X,x₁,x₂,x₃,x₄⟩ := a₁.sharedInaccessible v h rfl l z
  have r₀ := stageLevel.rank h v b
  rw [v.agree u h.1.1 (below_top b) (at_top _ _)] at r₀
  exact ⟨κ,η,_,_,_,_,_,_,_,_,_,_,_,_,_,X,g,t,br,s.inside,
    v.ordinals h.1.1 (at_top _ _) _ b,r₀,o.1.1,widthGuard.down o _,m,trivial,
    i _ (by simp [lowData]),i _ (by simp [lowData]),y.width,y.labels,z.1.1,
    widthGuard.down z _,x₁,x₃,x₂,x₄⟩

end IU13B2.Dyadic.InternalTree.Loom

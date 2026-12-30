import B2RowBoundWord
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
/-- The earlier issued response stays fixed while the next play requests
    a later domain. Its image domain covers the entire request. -/
structure returnedAcross (V : ZFCModel.{0}) (δ H X T η μ ℓ ν w B j : V.obj) : Prop where
  witness : ∃ D : returnData V, ∃ L q, D.edge X (V.app H η) μ w B j L q
  first : V.mem ℓ w
  later : V.mem ν w
  small : V.mem w δ
  link : cutStep V X T B j w (fun x => V.mem x ℓ)
  same : V.app j δ = δ
  rises : V.mem ν (V.app j μ)
  below : V.mem (V.app j μ) δ
  fixed : ∀ x, V.mem x (V.app H μ) → V.app j x = x
  trace : ∀ P, V.mem P X → ∀ x, V.mem x (V.app H μ) → (V.mem x (V.app j P) ↔ V.mem x P)

theorem rootedAction.beyond
    (act : rootedAction r₀' X T i) (r : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (l : Woodin V δ) (u : ampleCarrier V δ a₀.H X) (s : stageTower V X)
    (st : segmentTower V X V.omega) (z : Inaccessible V ℓ)
    (h : V.mem δ X) (m₀ : Inaccessible V μ) (late : V.mem ν (V.app i δ)) :
    ∃ w B j, returnedAcross V δ a₀.H X T η μ ℓ ν w B j := by
  have eq := act.fixesWoodin r l u s z h
  rw [eq] at late
  have v := a₀.levelsOk
  have o := l.1.1.1
  have e := r₀'.issuer.ellδ
  obtain ⟨w,q,wd,p,a,_⟩ := a₀.highRank l (v.ordinals o (at_top _ _) _ late) e
  have n := ordinal_in_actual_rank o v (below_top wd) (ord_mem o late) a
  obtain ⟨D,B,j,L',p',edge,child⟩ := act.respond r l u s st z h p
    (by rwa [eq]) (widthGuard.down q _)
  have t := child.keepsHigh u s wd h (fun _ x => o.1 _ e _ x)
  exact ⟨_,_,_,⟨_,_,_,edge⟩,p,n,wd,child,t.1,edge.1.jump _ n,
    t.2 _ (o.1 _ r.small _ r.before),edge.fixedColumn v o r.small r.before m₀,
    fun _ m _ y => edge.traceColumn v o r.small r.before m₀
      (u.contains _ (column_level v r.small)) m y⟩

end IU13B2.Dyadic.InternalTree.Loom

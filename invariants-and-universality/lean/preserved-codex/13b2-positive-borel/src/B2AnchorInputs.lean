import B2AnchorTables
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



theorem subtreeLow.readings (l : subtreeLow a₁) (h : Inaccessible V η)
    (v : levels V η H') (p : A = V.app H' η) :
    seedReading V a₁.f a₁.I a₁.E₁ ∧ seedReading V a₁.f a₁.V₀ a₁.E₂ := by
  subst A
  obtain ⟨i,r⟩ := a₁.raw
  have t := a₁.issuer
  have tr := t.el.map_trans t.ty (issuer_below t _ t.ax) a₁.before
  have s' := a₁.labelImage l.crit (chartBase.rank h v) l.tuples
  have a := a₁.after _ (a₁.step.1.2 _ l.tuples).1
  have z := subtreeProduct a₁.step a₁.before a₁.after l.tuples l.src a₁.edge.sourcePairs
  have g : ∀ x, V.mem x a₁.I → V.mem x a₁.T ∧ V.app i x = x := fun x b =>
    ⟨a _ (s' _ b),r.seed l.crit (a _ (s' _ b)) b⟩
  refine ⟨seedReading.byFactor r a₁.edge.table a₁.edge.read₁
    (rank_power_mem h v l.tuples) g,seedReading.byFactor r a₁.edge.table₂
      a₁.edge.read₂ (rank_power_mem h v l.src) ?_⟩
  intro x b
  obtain ⟨y,u,m,n,rfl⟩ := (a₁.edge.targetPairs _).mp b
  have c := a₁.after _ (a₁.step.1.2 _ l.src).1 _
    ((z _).mpr ⟨_,_,s' _ m,s' _ n,rfl⟩)
  exact ⟨c,by rw [r.el.ordered a₁.after tr c,(g _ m).2,(g _ n).2]⟩


end IU13B2.Dyadic.InternalTree.Loom

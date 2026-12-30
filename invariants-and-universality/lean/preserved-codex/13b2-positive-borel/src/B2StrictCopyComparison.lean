import B2StrictCopyFold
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


theorem rankMargin.strictFold (r : rankMargin V X B D α)
    (h : strictCarrier V B) (e : innerEmbedding V T B j)
    (z : V.mem Z T) (eq : V.app j Z = D)
    (t : stageChart V A Z p) (s₁ : ∀ x, V.mem x A → V.app j (V.app p x) = V.app u x)
    (m : V.mem k T) (w : Inaccessible V (V.app j k)) (b : V.mem (V.app j k) α)
    (tr : smallTransfer V T k N) :
    ∃ Q Y i π c, protectedFold V X B D A T j Z p k u N Q Y i π c ∧
      V.app π Q = Q ∧ ∀ x, V.mem x Y → V.app c x = V.app j (V.app π x) := by
  subst D
  obtain ⟨Q,Y,i,π,f⟩ := r.innerFold h e z t m w b tr
  have o := (e.width h m w).1
  have d := f.descent
  obtain ⟨q,g,_,l⟩ := r.agree b w.1.1 (e.map.2 _ f.rank).1 f.image
  obtain ⟨j₀,a,y⟩ := h.restrict e z
  have km : V.mem k Z := (e.member m z).mp (r.level.ordinalSub r.ord r.trans r.height _ b)
  have s' := (stageTower.shift a t.target r.small km).mpr r.lower.2.2.2.1
  have p₀ := (stageLevel.image a t.target r.small km f.strict).mpr (by rw [y _ km,y _ f.strict]; exact l)
  obtain ⟨m₁,m₂,f₀⟩ := stageTower.fixedRank d.chart.embedding d.chart.chart.target t.target
    s' d.width o d.fixed f.strict p₀ d.chart.cover d.chart.fixed
  obtain ⟨c,c',v⟩ := actual_elementary_composition d.chart.embedding a
  have law (x) (v₀ : V.mem x Y) : V.app c x = V.app j (V.app π x) :=
    (v _ v₀).trans (y _ (d.chart.embedding.1.2 _ v₀).1)
  have a₀ : stageMediator V A Y (V.app j Z) i u c := by
    refine ⟨d.chart.chart,r.small,c',?_⟩
    intro x n
    rw [law _ (d.chart.chart.arrow.1.2 _ n).1,d.chart.commutes _ n,s₁ _ n]
  refine ⟨Q,Y,i,π,c,⟨f,a₀,a₀.regular r.lower,?_,m₁,m₂,q,g,?_,?_⟩,f₀,law⟩
  · rw [law _ d.width,d.fixed]
  · rw [law _ m₁,f₀]
  intro x z₀
  rw [law _ (d.chart.cover _ z₀),d.chart.fixed _ z₀]

end IU13B2.Dyadic.InternalTree.Loom

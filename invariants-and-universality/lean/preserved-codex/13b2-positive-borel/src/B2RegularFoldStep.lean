import B2RegularFoldRetain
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


structure protectedFold (V : ZFCModel.{0}) (X B D A T j Z p k u N Q Y i π c : V.obj) : Prop where
  descent : foldedPosition V T A Z p k N j B Q Y i π
  chart : stageMediator V A Y D i u c
  regular : regularClosure V Y V.omega
  width : V.app c k = V.app j k
  member : V.mem Q Y
  low : stageLevel V Y k Q
  high : V.mem (V.app j Q) X
  level : stageLevel V X (V.app j k) (V.app j Q)
  image : V.app c Q = V.app j Q
  pointwise : ∀ x, V.mem x Q → V.app c x = V.app j x

theorem rankMargin.descent (r : rankMargin V X B D α)
    (a : V.isTrans T) (e : Elementary V T B j)
    (z : V.mem Z T) (eq : V.app j Z = D)
    (t : stageChart V A Z p) (s₁ : ∀ x, V.mem x A → V.app j (V.app p x) = V.app u x)
    (m : V.mem k T) (w : Inaccessible V (V.app j k)) (b : V.mem (V.app j k) α)
    (tr : smallTransfer V T k N) :
    ∃ Q Y i π c, protectedFold V X B D A T j Z p k u N Q Y i π c := by
  subst D
  have ca := (regularClosure.shift e a r.trans m).mpr r.closure
  obtain ⟨Q,Y,i,π,f⟩ := t.regularDescent ca a e r.trans m w z r.height r.ord r.level b tr
  obtain ⟨q,l,h,y,g⟩ := f.compress a e z t.target m r w b
  obtain ⟨c,c',p⟩ := f.mediator a r.trans e z r.small s₁
  refine ⟨Q,Y,i,π,c,f,c',c'.regular r.lower,?_,q,l,y,g,?_,?_⟩
  · rw [p _ f.descent.width,f.descent.fixed]
  · rw [p _ q,h]
  intro x b₁
  rw [p _ (f.descent.chart.cover _ b₁),f.descent.chart.fixed _ b₁]

end IU13B2.Dyadic.InternalTree.Loom

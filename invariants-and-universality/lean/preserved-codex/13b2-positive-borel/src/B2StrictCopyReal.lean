import B2StrictCopyNames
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


structure comparedSpan (V : ZFCModel.{0}) (X B j K I e A T p i g : V.obj) : Prop where
  space : seedImage V X B j K I e A
  collapse : innerIso V B A T p
  forward : innerEmbedding V X T i
  returnMap : innerEmbedding V T B g
  low : V.Map g T A
  onto : V.Onto g T A
  read : ∀ x, V.mem x A → V.app g (V.app p x) = x
  arrows : ∀ x, V.mem x X → V.app g (V.app i x) = V.app j x
  labels : ∀ a, V.mem a I → V.mem (V.app e a) A
  strict : strictCarrier V T

theorem selectedSupport.compare (s₁ : selectedSupport V X B j K Y N e I ℓ)
    (h : seedGenerators V X) (q : ∀ φ, shortChoice V X φ) :
    ∃ A T p i g, comparedSpan V X B j K I e A T p i g := by
  obtain ⟨A,a⟩ := s₁.make
  obtain ⟨T,p,t⟩ := (s₁.hull a q).shrink
  have m := s₁.constant a h
  obtain ⟨i,c,l⟩ := innerEmbedding.lifted s₁.arrow s₁.source.trans t m
  obtain ⟨g,b,u,v,z⟩ := t.back
  refine ⟨A,T,p,i,g,a,t,c,b,u,v,z,?_,fun _ => s₁.seen a h,s₁.high.pull b (c.map.2 _ s₁.domain).1⟩
  intro x w
  rw [l _ w,z _ (m.2 _ w).1]

variable {g₁ : V.obj}

theorem comparedSpan.inverse (d : comparedSpan V X B j K I e A T p i g₁)
    (m : V.mem x T) : V.app p (V.app g₁ x) = x := by
  apply d.returnMap.inj _ _ (d.collapse.map.2 _ (d.low.2 _ m).1).1 m
  exact d.read _ (d.low.2 _ m).1

theorem comparedSpan.represent (d : comparedSpan V X B j K I e A T p i g₁)
    (m : V.mem x T) :
    ∃ f, V.mem f X ∧ ∃ D, V.mem D X ∧ V.Map f K D ∧
      ∃ a, V.mem a I ∧ V.atPair (V.app j f) (V.app e a) (V.app g₁ x) :=
  ((d.space _).mp (d.low.2 _ m).1).2

end IU13B2.Dyadic.InternalTree.Loom

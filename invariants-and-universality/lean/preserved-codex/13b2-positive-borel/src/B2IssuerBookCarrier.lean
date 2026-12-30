import B2IssuerBookUniform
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


variable {C J₁ O₁ U₁ F₁ ω₁ ζ : V.obj}

theorem returnCut.issued
    (f₀ : returnCut V C μ ℓ j J₁ K F E W q B N L σ)
    (s : seedBridge V C B N J₁ K Z P F E)
    (t : subtreeOwner V X μ ℓ J₁ K Z P F E)
    (b : V.mem μ C) (m : V.Ordinal μ) (u : V.Ordinal ℓ) :
    issuedRestriction V C B N μ ℓ J₁ K := by
  have c := (s.arrow.1.2 _ b).1
  have l : V.mem ℓ B := by
    rcases ord_trichotomy_native u (s.arrow.map_ordinal s.target b m) with rfl|p|p
    · exact c
    · exact s.target _ c _ p
    exact (IU16410.not_self V _ (f₀.jump _ p)).elim
  refine ⟨s.source,s.target,s.arrow.1,t.labels,?_,b,s.small,s.cover,f₀.jump,l,f₀.span⟩
  intro a x y v
  obtain ⟨_,_,w⟩ := (t.tuples a).mp x
  obtain ⟨i,_,e⟩ := w.1 _ v
  exact ⟨_,_,e⟩

theorem returnCut.node
    (u₀ : subtreeCarrier V (V.app L k) (V.app L (V.succ m)) j μ ℓ J₁ K Z P F E W q)
    (f₀ : returnCut V C μ ℓ j J₁ K F E W q B N U σ)
    (s : seedBridge V C B N J₁ K Z P F E)
    (b : V.mem C (V.app L k)) (a : V.mem η (V.app L k))
    (l : stageLevel V (V.app L k) η C) (o : V.Ordinal η) (r : widthGuard V (V.app L k) V.omega η)
    (d : V.mem μ η)
    (b₁ : V.mem B (V.app L m)) (y : V.mem N (V.app L m))
    (t : V.mem ℓ (V.app L m)) (c : V.mem J₁ (V.app L m))
    (w : V.Ordinal ℓ) (v : widthGuard V (V.app L m) V.omega ℓ)
    (x₁ : V.mem X (V.app L m)) (x₂ : stageLevel V (V.app L m) ℓ X)
    (x₃ : V.mem X (V.app L (V.succ m))) (x₄ : stageLevel V (V.app L (V.succ m)) ℓ X) :
    nodeWitness V L j k m C B N μ ℓ J₁ K η X := by
  have z := l.ordinalSub o u₀.trans a _ d
  refine ⟨f₀.issued s u₀.owns z (ord_mem o d) w,⟨b,a⟩,⟨b₁,y,t,c⟩,⟨o,r,l,d⟩,
    f₀.image.symm,?_,u₀.span,⟨w,v⟩,⟨x₁,x₂⟩,x₃,x₄⟩
  intro x a
  rw [← f₀.restriction _ a]
  exact (f₀.arrow.1.2 _ a).2

end IU13B2.Dyadic.InternalTree.Loom

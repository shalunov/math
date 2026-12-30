import B2PatternAdvance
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


variable (fp : frameCopy V L I J U F P A Z f π R')
variable (l₁ : oldPlayLabels V L I J T R X W d)
variable (nameW : V.mem W A) (nameB : V.mem B A) (w₁ : V.Map W V.omega B)
variable (nameR : V.mem R A) (nameT : V.mem T A) (t₁ : V.Map T V.omega D)
include fp l₁ nameW nameB w₁ nameR nameT t₁ in
theorem frameCopy.readLabels :
    stagePattern V (V.app f I) (V.app f J) (V.app f L) π T R X (V.app f W) d := by
  have p₀ := fp.placed
  have h := p₀.hull
  obtain ⟨m,e⟩ := h.naturals nameW nameB w₁
  have row {i} (iw : V.mem i V.omega) := h.entry w₁ nameW (h.nats _ iw) iw
  refine ⟨⟨_,m⟩,l₁.sizes,?_,?_,?_,?_,fun _ _ => fp.edgeRead l₁ nameW nameB w₁ nameR⟩
  · intro i iw
    rw [e _ iw]
    exact p₀.memberValue iw (row iw) (l₁.old _ iw)
  · intro i k iw kw t im km
    have a := (h.order p₀.order iw kw).mp t
    obtain ⟨j,r⟩ := p₀.tree.diagram.arrow _ _ iw kw (.inr a)
    obtain ⟨ua,ub,z,p⟩ := p₀.arrowValue iw kw (.inr a) r (row iw) (l₁.old _ iw)
    rw [e _ iw,e _ kw]
    exact ⟨_,_,z,p,p₀.memberValue kw ua ub,
      (h.c.reflects (row kw) ua).mpr (l₁.down _ _ _ iw kw a r im km)⟩
  · intro i iw im
    obtain ⟨g,q⟩ := p₀.tree.diagram.arrow _ _ V.laws.infinity.1.1 iw (p₀.tree.root _ iw)
    have b := (l₁.sizes.2 _ iw).1
    obtain ⟨xa,a⟩ := l₁.digit _ _ iw q im
    obtain ⟨ga,_,c⟩ := fp.rootValue iw q (h.entry t₁ nameT (h.nats _ b) b) xa
    rw [e _ iw]
    exact ⟨_,c,(h.c.reflects (row iw) ga).mpr a⟩
  intro i k iw kw t
  exact l₁.active _ _ iw kw ((h.order p₀.order iw kw).mp t)

end IU13B2.Dyadic.InternalTree.Loom

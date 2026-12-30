import B2PatternRoot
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
include fp l₁ nameW nameB w₁ nameR in
theorem frameCopy.edgeRead
    (iw : V.mem i V.omega) (kw : V.mem k V.omega)
    (lt : V.atPair (V.app f I) i k) (im : V.mem i X) :
    ∃ j u z h, V.atPair (V.app f J) (V.ordered i k) j ∧ V.atPair j (V.app (V.app f W) i) u ∧
      V.mem u (V.app (V.app f L) k) ∧ V.mem z (V.app (V.app f L) k) ∧
      atStage V (V.app f I) (V.app f J) (V.app f L) π k h R ∧
      V.mem u z ∧ V.mem (V.app (V.app f W) k) z ∧ V.mem z h := by
  have p₀ := fp.placed
  have h := p₀.hull
  have z := V.laws.infinity.1.1
  have a := (h.order p₀.order iw kw).mp lt
  obtain ⟨j,r⟩ := p₀.tree.diagram.arrow _ _ iw kw (.inr a)
  obtain ⟨g,q⟩ := p₀.tree.diagram.arrow _ _ z kw (p₀.tree.root _ kw)
  obtain ⟨rm,edge⟩ := l₁.continues _ _ _ _ iw kw a r q im
  obtain ⟨ga,gb,c⟩ := fp.rootValue kw q nameR rm
  obtain ⟨ua,ub,t,p⟩ := p₀.arrowValue iw kw (.inr a) r (h.entry w₁ nameW (h.nats _ iw) iw) (l₁.old _ iw)
  have yn := h.entry w₁ nameW (h.nats _ kw) kw
  have ha := h.doubleton ua yn
  have hm := p₀.tree.diagram.ranks _ kw _ gb _ edge
  have e := (h.naturals nameW nameB w₁).2
  rw [e _ iw,e _ kw]
  exact ⟨_,_,_,_,t,p,p₀.memberValue kw ua ub,p₀.memberValue kw ha hm,c,
    (h.c.reflects ua ha).mpr ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    (h.c.reflects yn ha).mpr ((V.laws.pair_spec _ _ _).mpr (.inr rfl)),
    (h.c.reflects ha ga).mpr edge⟩

end IU13B2.Dyadic.InternalTree.Loom

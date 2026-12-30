import B2IssuerBookRise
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

structure nodeWitness (V : ZFCModel.{0}) (L j k m C B N μ ℓ J₁ K η E : V.obj) : Prop where
  core : issuedRestriction V C B N μ ℓ J₁ K
  early : V.mem C (V.app L k) ∧ V.mem η (V.app L k)
  late : V.mem B (V.app L m) ∧ V.mem N (V.app L m) ∧ V.mem ℓ (V.app L m) ∧ V.mem J₁ (V.app L m)
  cap : V.Ordinal η ∧ widthGuard V (V.app L k) V.omega η ∧ stageLevel V (V.app L k) η C ∧ V.mem μ η
  image : V.app j C = B
  graph : ∀ z, V.mem z C → V.atPair N z (V.app j z)
  span : NominalSpan V (V.app L k) (V.app L (V.succ m)) j J₁
  large : V.Ordinal ℓ ∧ widthGuard V (V.app L m) V.omega ℓ
  old : V.mem E (V.app L m) ∧ stageLevel V (V.app L m) ℓ E
  new : V.mem E (V.app L (V.succ m)) ∧ stageLevel V (V.app L (V.succ m)) ℓ E

def nodeIssuers (V : ZFCModel.{0}) (L I J D : V.obj) :=
  (∃ O₁, V.Map D V.omega O₁) ∧
  (∀ n, V.mem n V.omega → V.mem (V.app D n) (V.app D (V.succ n))) ∧
  ∀ k m j, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
    StageArrow V J k (V.succ m) j →
    ∃ C B N μ J₁ K η E, nodeWitness V L j k m C B N μ (V.app D m) J₁ K η E ∧
      (V.mem k m → V.mem η (V.app D k))

theorem nodeIssuers.level (h : nodeIssuers V L I J D)
    (p₀ : fixedFrame V L I J U F) (w : V.mem m V.omega) :
    V.Ordinal (V.app D m) ∧ V.mem (V.app D m) (V.app L m) ∧
      ∃ E, V.mem E (V.app L m) ∧ stageLevel V (V.app L m) (V.app D m) E ∧
        V.mem E (V.app L (V.succ m)) ∧ stageLevel V (V.app L (V.succ m)) (V.app D m) E := by
  obtain ⟨k,q⟩ := p₀.pred _ w
  have y := V.laws.infinity.1.2 _ w
  have v := V.omega_ord.1 _ y _ (p₀.forward _ _ q.1)
  obtain ⟨j,b⟩ := p₀.diagram.arrow _ _ v y (.inr q.1)
  obtain ⟨_,_,_,_,_,_,_,E,s,_⟩ := h.2.2 _ _ _ v w q b
  exact ⟨s.large.1,s.late.2.2.1,E,s.old.1,s.old.2,s.new⟩

end IU13B2.Dyadic.InternalTree.Loom

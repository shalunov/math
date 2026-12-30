import B2IssuerBookSpan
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

theorem issuerCoreGraph.iff :
    issuerCoreGraph V V.omega C B N μ ℓ J₁ K ↔ issuedRestriction V C B N μ ℓ J₁ K := by
  constructor
  · rintro ⟨x,y,g,a,b,c,d,⟨_,q,t⟩,⟨_,r,w⟩,u,s⟩
    rw [← map_at g q] at t
    rw [← map_at g r] at w
    exact ⟨x,y,g,a,b,c,d,t,w,u,(spanGraph.iff g).mp s⟩
  intro p
  exact ⟨p.source,p.target,p.graph,p.labels,p.pure,p.critical,p.domain,
    ⟨_,(p.graph.2 _ p.domain).2,p.cover⟩,⟨_,(p.graph.2 _ p.critical).2,p.jump⟩,
    p.width,(spanGraph.iff p.graph).mpr p.span⟩

def issuerTest (V : ZFCModel.{0}) (ω₁ W X Y Z j k m C B N μ ℓ J₁ K η E : V.obj) :=
  issuerCoreGraph V ω₁ C B N μ ℓ J₁ K ∧
  V.mem C X ∧ V.mem η X ∧ V.mem B Y ∧ V.mem N Y ∧ V.mem ℓ Y ∧ V.mem J₁ Y ∧
  V.Ordinal η ∧ widthGuard V X ω₁ η ∧ stageLevel V X η C ∧ V.mem μ η ∧
  (∀ t, V.mem k m → V.atPair W k t → V.mem C t ∧ V.isTrans t) ∧
  V.atPair j C B ∧ (∀ z, V.mem z C → ∃ t, V.atPair j z t ∧ V.atPair N z t) ∧
  spanGraph V X Z j J₁ ∧ V.Ordinal ℓ ∧ widthGuard V Y ω₁ ℓ ∧
  V.mem E Y ∧ stageLevel V Y ℓ E ∧ V.mem E Z ∧ stageLevel V Z ℓ E ∧ V.atPair W m E

theorem issuerTest.definable (ω w x y z j k m c b n a l i q u e : Nat) :
    V.D (fun s => issuerTest V (s ω) (s w) (s x) (s y) (s z) (s j) (s k) (s m)
      (s c) (s b) (s n) (s a) (s l) (s i) (s q) (s u) (s e)) := by
  unfold issuerTest
  apply ZFCModel.D.both
  · apply issuerCoreGraph.definable
  unfold IU16410.Sets.Ordinal IU16410.Sets.isTrans stageLevel rowLevels spanGraph
  repeat' first | apply widthGuard.definable | apply ZFCModel.D.both | sets16410

end IU13B2.Dyadic.InternalTree.Loom

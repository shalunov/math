import B2SectionLocalRestrict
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


structure oldRestriction (V : ZFCModel.{0})
    (A W X Y M N j k m C B h μ ℓ I K η : V.obj) : Prop where
  core : issuedRestriction V C B h μ ℓ I K
  data : V.mem C A ∧ V.mem B A ∧ V.mem h A ∧ V.mem μ A ∧ V.mem ℓ A ∧ V.mem I A ∧ V.mem K A ∧ V.mem η A
  early : V.mem C X ∧ V.mem η X
  late : V.mem B Y ∧ V.mem h Y ∧ V.mem ℓ Y ∧ V.mem I Y
  height : V.Ordinal η
  guard : widthGuard V X V.omega η
  rank : stageLevel V X η C
  bound : V.mem μ η
  prior : ∀ Z, V.mem k m → V.atPair W k Z → V.mem C Z ∧ V.isTrans Z
  image : V.app j C = B
  graph : ∀ z, V.mem z C → V.atPair h z (V.app j z)
  span : NominalSpan V M N j I

structure lowerRecord (V : ZFCModel.{0}) (X Y c e j C B h μ ℓ I K η : V.obj) : Prop where
  core : issuedRestriction V C B h μ ℓ I K
  cut : V.mem C X
  cap : V.mem η X
  height : V.Ordinal η
  guard : widthGuard V X V.omega η
  rank : stageLevel V X η C
  bound : V.mem μ η
  output : V.mem B Y
  labels : V.mem I Y
  target : V.mem ℓ Y
  stored : V.mem h Y
  image : V.app j (V.app c C) = V.app e B
  agrees : ∀ z, V.mem z C → V.app j (V.app c z) = V.app e (V.app h z)

theorem stageMediator.pullCut (p₀ : stageMediator V Q X D v π c)
    (r : regularClosure V D V.omega)
    (a : V.mem A X) (m : V.mem η X)
    (o : V.Ordinal (V.app c η))
    (w : widthGuard V D V.omega (V.app c η))
    (b : stageLevel V D (V.app c η) (V.app c A)) :
    V.Ordinal η ∧ widthGuard V X V.omega η ∧ stageLevel V X η A := by
  have t := innerEmbedding.ofFull p₀.lift p₀.graph.target p₀.full
  have z := (p₀.regular r).1
  rw [← t.sameOmega z r.1] at w
  have u : relativeTicket V (fun _ s => V.Ordinal (s 0)) :=
    relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  exact ⟨(t.read u (V.env η) (fun _ => m)).mpr o,
    (t.read (widthGuard.ticket V 0 1) (push V.omega (V.env η))
      (by rintro (_|n); exact z; exact m)).mpr w,
    (stageLevel.image p₀.lift t.tx t.ty m a).mpr b⟩

end IU13B2.Dyadic.InternalTree.Loom

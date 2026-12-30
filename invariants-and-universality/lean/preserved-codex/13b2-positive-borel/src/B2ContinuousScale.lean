import B2ContinuousRange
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


def scaleOrder (V : ZFCModel.{0}) (g : V.obj) :=
  ∀ x y, V.atPair g x y → ∀ z t, V.atPair g z t → V.mem x z → V.mem y t

structure scaleSegment (V : ZFCModel.{0}) (X β γ χ g : V.obj) : Prop where
  domain : V.mem γ X
  top : V.mem χ X
  ord : V.Ordinal χ
  graph : V.mem g X
  maps : V.Map g γ χ
  marks : stageMarked V X β g
  grows : scaleOrder V g

theorem scaleSegment.exist (h : Inaccessible V κ)
    (v : levels V κ H) (x : X = V.app H κ) (a : V.mem β κ) (b : V.mem γ κ) :
    ∃ χ g, scaleSegment V X β γ χ g := by
  subst X
  obtain ⟨r,m,mark,t⟩ := regularScale h v a
  obtain ⟨g,y,z⟩ := chartRestrict m (h.1.1.1 _ b) (fun _ p => p)
  have s₁ : V.Map g γ (V.app r γ) := by
    refine ⟨y.1,fun i p => ⟨?_,(y.2 _ p).2⟩⟩
    rw [z i p]
    exact t i _ p b
  have l := v.ordinals h.1.1 (at_top _ _)
  have d := (m.2 _ b).1
  refine ⟨_,_,l _ b,l _ d,ord_mem h.1.1 d,rank_map_mem h v (l _ b) (l _ d) s₁,s₁,?_,?_⟩
  · intro x y' p
    have w := (pair_domain s₁ p).1
    rw [← map_at s₁ p,z _ w]
    have u := mark _ (h.1.1.1 _ b _ w)
    exact ⟨u.1,stageRegular.ofRegular u.2 _⟩
  intro x y' p i z' q xz
  have iw := (pair_domain s₁ q).1
  rw [← map_at s₁ p,← map_at s₁ q,z _ (pair_domain s₁ p).1,z _ iw]
  exact t _ _ xz (h.1.1.1 _ b _ iw)

theorem scaleSegment.shift (u : scaleSegment V X β γ χ f)
    (e : IU13B1.Large.Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (bx : V.mem β X) :
    scaleSegment V Y (V.app j β) (V.app j γ) (V.app j χ) (V.app j f) := by
  have r : relativeTicket V (fun _ s => scaleOrder V (s 0)) := by
    unfold scaleOrder
    apply relativeTicket.eachEdge
    apply relativeTicket.eachEdge
    exact relativeTicket.imp (relativeTicket.mem _ 3 1) (relativeTicket.mem _ 2 0)
  exact ⟨(e.1.2 _ u.domain).1,(e.1.2 _ u.top).1,e.map_ordinal ty u.top u.ord,(e.1.2 _ u.graph).1,
    elementary_literal_map_image e tx ty u.domain u.top u.graph u.maps,u.marks.shift e tx ty bx u.graph,
    ((innerEmbedding.ofFull e tx ty).read r (V.env f) (fun _ => u.graph)).mp u.grows⟩

end IU13B2.Dyadic.InternalTree.Loom

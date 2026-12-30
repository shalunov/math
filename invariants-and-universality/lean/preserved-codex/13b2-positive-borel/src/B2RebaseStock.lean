import B2RebaseCut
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



def lowData (B f ℓ I P E F L q : V.obj) : List V.obj := [ℓ,B,f,I,P,E,F,L,q]

variable (p₀ : lowCopy V A B f k ℓ I K Z P E F L q)

include p₀ in
theorem lowCopy.owner (h : Inaccessible V σ) (v : levels V σ H) (u : V.mem ℓ σ) :
    subtreeOwner V (V.app H σ) k ℓ I K Z P E F := by
  have a := p₀.bridge.unary
  have b := p₀.bridge.binary
  have l := h.1.1.1 _ u _ p₀.smaller
  have ord := v.ordinals h.1.1 (at_top _ _)
  have c := tuplesLow v h l (fun x => (p₀.tuples x).mp)
  have d := tuplesLow (K:=I) v h u (fun x hx =>
    (subtreeTuples.distinct.mpr ((p₀.labels x).mp hx)).1)
  have g := column_product h v c c p₀.bridge.product
  have e := column_product h v d d p₀.bridge.labels
  have tr := v.trans h.1.1 (at_top _ _)
  exact ⟨ord _ l,ord _ u,p₀.smaller,p₀.labels,p₀.tuples,p₀.bridge.product,p₀.bridge.labels,
    (earlierTable.rank h v c d a).table tr c d
      (rank_map_mem h v (rank_power_mem h v c) (rank_power_mem h v d) a),
    (earlierTable.rank h v g e b).table tr g e
      (rank_map_mem h v (rank_power_mem h v g) (rank_power_mem h v e) b)⟩

include p₀ in
theorem lowCopy.rank (h : Inaccessible V σ) (v : levels V σ H) (u : V.mem ℓ σ)
    (a : V.mem A (V.app H σ)) :
    ∀ z ∈ lowData (V := V) B f ℓ I P E F L q, V.mem z (V.app H σ) := by
  have s' := p₀.owner h v u
  have r := (stageRecords.full h v _ a _ s'.unary.output _ s'.unary.input _ s'.unary.owns _
    s'.binary.owns).recovers p₀.bridge.target p₀.quotient
  have z := rank_map_mem h v a r.2.1 p₀.bridge.arrow.1
  intro x m
  simp only [lowData,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s'.width
  · exact r.2.1
  · exact z
  · exact s'.unary.output
  · exact s'.binary.output
  · exact s'.unary.owns
  · exact s'.binary.owns
  · exact r.1
  exact r.2.2

end IU13B2.Dyadic.InternalTree.Loom

import B2SectionEdgeCofinal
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


theorem fixedFrame.pushCover (r : fixedFrame V L I J U F)
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L V.empty = V.app H κ)
    (kw : V.mem k V.omega) (nw : V.mem n V.omega)
    (lt : V.atPair I k n) (ar : StageArrow V J k n j)
    (co : rootCover V L J H κ k) (span : NominalSpan V (V.app L k) (V.app L n) j K) :
    rootCover V L J H κ n := by
  have a := V.laws.infinity.1.1
  have d := r.diagram
  have e := d.admissible _ _ _ kw nw (.inr lt) ar
  obtain ⟨i,t⟩ := d.arrow _ _ a nw (r.root _ nw)
  have tr := d.admissible _ _ _ a nw (r.root _ nw) t
  have lift (y) (m : V.mem y (V.app L k)) :
      ∃ b, V.mem b κ ∧ V.mem (V.app j y) (V.app i (V.app H b)) ∧ V.isTrans (V.app i (V.app H b)) := by
    obtain ⟨g,b,p,u,c⟩ := (r.coversAt v x kw).mp co _ m
    have bm : V.mem (V.app H b) (V.app L V.empty) := by rw [x];exact column_level v u
    refine ⟨_,u,?_,tr.map_trans (d.ranks _ nw) bm (v.trans h.1.1 (below_top u))⟩
    rw [d.cocycle _ _ _ _ _ _ a kw nw (r.root _ kw) (.inr lt) p ar t _ bm]
    exact (e.mem_iff m ((d.admissible _ _ _ a kw (r.root _ kw) p).1.2 _ bm).1).mpr c
  apply (r.coversAt v x nw).mpr
  intro z zm
  rcases span _ zm with ⟨y,m,rfl⟩|⟨y,b,m,_,_,p,_⟩
  · obtain ⟨_,d₀,u,_⟩ := lift _ m
    exact ⟨_,_,t,d₀,u⟩
  obtain ⟨_,d₀,u,q⟩ := lift _ m
  have ip := q _ u _ p
  have bp := q _ ip (V.pair b z) ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ⟨_,_,t,d₀,q _ bp _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

end IU13B2.Dyadic.InternalTree.Loom

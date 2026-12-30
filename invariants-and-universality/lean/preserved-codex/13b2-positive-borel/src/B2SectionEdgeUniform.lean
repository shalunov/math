import B2SectionEdgeCollect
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


theorem fixedFrame.uniformRoot (r : fixedFrame V L I J U F)
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L V.empty = V.app H κ)
    (m : V.mem η κ) (cnt : Count V G₁)
    (span : ∀ k m j, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
      StageArrow V J k (V.succ m) j → ∃ K, NominalSpan V (V.app L k) (V.app L (V.succ m)) j K) :
    ∃ β, V.mem β κ ∧ V.mem η β ∧
      ∀ n z, V.mem n V.omega → V.mem z G₁ → V.mem z (V.app L n) → rootBound V L J β n z := by
  obtain ⟨τ,l,b₀⟩ := r.collectRoot h v (r.coverAll h v x span) cnt
  obtain ⟨β,p,q,t⟩ : ∃ β, V.mem β κ ∧ V.mem η β ∧ V.sub τ β := by
    rcases V.ord_compare (ord_mem h.1.1 m) (ord_mem h.1.1 l) with g|g
    · exact ⟨_,inaccessible_no_last_rank h _ m,at_top _ _,fun _ a => below_top (g _ a)⟩
    exact ⟨_,l,g,fun _ a => a⟩
  refine ⟨_,p,q,?_⟩
  intro n z nw zg zm
  obtain ⟨g,b,a,k,c⟩ := b₀ _ _ nw zg zm
  have w := V.laws.infinity.1.1
  have e := r.diagram.admissible _ _ _ w nw (r.root _ nw) a
  rw [x] at e
  have t₁ := v.trans h.1.1 (at_top _ _)
  have t₂ := r.diagram.ranks _ nw
  have s' := (e.sub_iff t₁ t₂ (column_level v (h.1.1.1 _ p _ (t _ k))) (column_level v p)).mpr
    (v.mono h.1.1 (below_top p) (t _ k))
  exact ⟨_,_,a,(e.1.2 _ (column_level v p)).1,
    (stageLevel.image e t₁ t₂ (v.ordinals h.1.1 (at_top _ _) _ p)
      (column_level v p)).mp (stageLevel.rank h v p),s' _ c⟩

end IU13B2.Dyadic.InternalTree.Loom

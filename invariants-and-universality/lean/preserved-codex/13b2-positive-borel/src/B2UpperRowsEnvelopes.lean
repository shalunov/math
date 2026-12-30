import B2UpperRowsPlan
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


theorem ampleCarrier.restrict (h : ampleCarrier V δ W X)
    (a : Inaccessible V η) (v : levels V η H) (d : V.mem η δ) :
    ampleCarrier V η H X := by
  have s := h.base.mono h.large.1.1 (at_top _ _) d
  rw [h.base.agree v h.large.1.1 (below_top d) (at_top _ _)] at s
  exact ⟨a,v,fun _ x => h.contains _ (s _ x),fun _ x => h.stocks _ (s _ x),
    fun _ x => h.sets _ (s _ x)⟩

theorem ampleCarrier.envelope (h : ampleCarrier V η H X)
    (k₀ : V.mem K (V.app H η)) (r : subtreeRoster V X I K E W)
    (u : V.mem x W) (z : V.mem y W) :
    ∃ B P, pairedEnvelope V X (V.app H η) x y B P := by
  obtain ⟨b,t,bx,by'⟩ := pairRows u z
  have d := h.base.trans h.large.1.1 (at_top _ _) _ (rank_omega_mem h.large h.base)
  have i := rank_pair_mem h.large h.base (d _ V.laws.infinity.1.1)
    (d _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1))
  obtain ⟨P,p⟩ := V.cartesian (V.pair V.empty (V.succ V.empty)) K
  obtain ⟨B,s',e⟩ := r.outputs t p
  have a := column_product h.large h.base i k₀ p
  refine ⟨_,_,a,h.sets _ a _ s' ?_,s',?_,?_⟩
  · intro j m
    obtain ⟨_,_,_,_,_,bq,eq,t'⟩ := (e _).mp m
    exact r.bound (pair_domain t bq).2 _ _ eq _ _ t'
  · exact fun _ _ eq _ _ o => (e _).mpr ⟨_,_,_,_,_,bx,eq,o⟩
  exact fun _ _ eq _ _ o => (e _).mpr ⟨_,_,_,_,_,by',eq,o⟩

end IU13B2.Dyadic.InternalTree.Loom

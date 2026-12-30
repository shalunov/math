import B2SpanBoundSize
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


theorem subtreeCarrier.keepsBySpan
    (a : subtreeCarrier V X T i κ ℓ I K Z P E F W q)
    (u : V.sub I (V.app i K)) (k : V.mem K X)
    (h : Inaccessible V δ) (v : levels V δ L) (l : V.mem ℓ δ) (z : V.mem δ X) :
    V.app i δ = δ ∧ ∀ x, V.mem x δ → V.mem (V.app i x) δ := by
  have km := tuplesLow v h (h.1.1.1 _ l _ a.owns.less) (fun _ e => (a.owns.tuples _).mp e)
  have im : V.mem I (V.app L δ) := by
    apply tuplesLow v h l
    intro x w
    obtain ⟨n,e,m⟩ := ((a.owns.labels _).mp w).1
    exact ⟨_,e,m.map⟩
  have low : ∀ x, V.mem x δ → V.mem (V.app i x) δ := by
    intro β b
    have y := a.trans _ z _ b
    have o := a.arrow.map_ordinal a.target y (ord_mem h.1.1 b)
    obtain ⟨R,r⟩ := V.cartesian K β
    obtain ⟨U,t⟩ := V.cartesian (V.power R) I
    have m := column_product h v km (v.ordinals h.1.1 (at_top _ _) _ b) r
    have bound := column_product h v (rank_power_mem h v m) im t
    obtain ⟨α,hα,s⟩ := rank_member_small h v bound
    exact ordinal_in_actual_rank h.1.1 v (at_top _ _) o
      (rank_mem_of_small_transitive h v ⟨α,hα,ZFCModel.trans (a.traceSize u k y r t) s⟩ o.1)
  refine ⟨V.laws.ext _ _ (fun x => ⟨?_,a.arrow.ordinal_sub_image a.trans a.target z h.1.1 x⟩),low⟩
  intro hit
  obtain ⟨β,t₁,t₂⟩ := a.bounds u k z h.2.2.1 (rank_member_small h v km) hit
  exact h.1.1.1 _ (low _ t₁) _ t₂

end IU13B2.Dyadic.InternalTree.Loom

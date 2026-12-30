import B2ReturnSupports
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


theorem subtreePower.inRank (r : subtreePower V Y A P)
    (v : levels V η H) (t : V.sub (V.app H η) Y)
    (a : V.mem A (V.app H η)) : P = V.power A := by
  apply V.laws.ext
  intro x
  rw [r,V.laws.power_spec]
  exact ⟨And.right,fun q => ⟨t _ (rank_subset_mem v a q),q⟩⟩

theorem subtreeTable.inRank (r : subtreeTable V Y K I E)
    (v : levels V η H) (h : Inaccessible V η) (t : V.sub (V.app H η) Y)
    (k : V.mem K (V.app H η)) (i : V.mem I (V.app H η)) :
    subtreeTable V (V.app H η) K I E ∧ V.Map E (V.power K) (V.power I) := by
  obtain ⟨P,Q,d,e,m⟩ := r.total
  rw [d.inRank v t k,e.inRank v t i] at m
  have tr := v.trans h.1.1 (at_top _ _)
  exact ⟨(earlierTable.rank h v k i m).table tr k i
    (rank_map_mem h v (rank_power_mem h v k) (rank_power_mem h v i) m),m⟩

theorem subtreeOwner.inRank (r : subtreeOwner V Y k ℓ I K Z P E F)
    (v : levels V η H) (h : Inaccessible V η) (t : V.sub (V.app H η) Y) (s : V.mem ℓ η) :
    subtreeOwner V (V.app H η) k ℓ I K Z P E F ∧
      V.Map E (V.power K) (V.power I) ∧ V.Map F (V.power Z) (V.power P) := by
  have b := h.1.1.1 _ s _ r.less
  have c := tuplesLow v h b (fun x => (r.tuples x).mp)
  have a := tuplesLow (K:=I) v h s (fun x hx => (subtreeTuples.distinct.mpr ((r.labels x).mp hx)).1)
  have e := r.unary.inRank v h t c a
  have f := r.binary.inRank v h t (column_product h v c c r.src) (column_product h v a a r.dst)
  have m := v.ordinals h.1.1 (at_top _ _)
  exact ⟨⟨m _ b,m _ s,r.less,r.labels,r.tuples,r.src,r.dst,e.1,f.1⟩,e.2,f.2⟩

end IU13B2.Dyadic.InternalTree.Loom

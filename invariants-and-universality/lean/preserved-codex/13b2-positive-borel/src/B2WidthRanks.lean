import B2WidthSmall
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


theorem stageTower.fullBelow (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (q : stageTower V X) (l : Inaccessible V ℓ) (v : levels V ℓ H)
    (s' : V.sub (V.app H ℓ) Y)
    (fix : ∀ x, V.mem x ℓ → V.mem x X ∧ V.app j x = x) :
    ∀ x, V.mem x (V.app H ℓ) → V.mem x X ∧ V.app j x = x := by
  apply fixed_on_covered a e (v.trans l.1.1 (at_top _ _))
  intro x m
  obtain ⟨α,o,d⟩ := (v.2 _ (at_top _ _) _).mp m
  have r := inaccessible_no_last_rank l _ o
  have t := (v.2 _ (below_top r) _).mpr ⟨_,at_top _ _,d⟩
  obtain ⟨u,u₁⟩ := fix _ r
  obtain ⟨A,ax,ag,_⟩ := q _ u (ord_mem l.1.1 r)
  have h := (stageTower.shift e a b u).mp q
  have ya := (stageLevel.image e a b u ax).mp ag
  rw [u₁] at ya
  have p := column_level v r
  have z := h.unique (s' _ (v.ordinals l.1.1 (at_top _ _) _ r)) (ord_mem l.1.1 r)
    (e.1.2 _ ax).1 ya (s' _ p) (stageLevel.inLarger l v r s')
  obtain ⟨D,g,p₀,d₁,d₂⟩ := rank_level_small l v r
  obtain ⟨dm,de⟩ := fix _ g
  have covered : ∃ p, V.mem p Y ∧ widthCode V (V.app j D) (V.app j A) p := by
    rw [de,z]
    exact ⟨_,s' _ (rank_map_mem l v p (v.ordinals l.1.1 (at_top _ _) _ g) d₁),
      fun _ i => ⟨_,d₁.2 _ i⟩,fun _ i _ k _ _ w y => d₂ _ _ i k ((map_at d₁ w).trans (map_at d₁ y).symm)⟩
  apply widthCode.cover e a b dm ax _ covered _ (z.symm ▸ t)
  intro y k
  rw [de] at k
  exact fix _ (l.1.1.1 _ g _ k)

end IU13B2.Dyadic.InternalTree.Loom

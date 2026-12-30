import B2CompressBounds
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



theorem subtreeTable.raise (r : subtreeTable V Q K I E)
    (v : levels V η H) (t : V.sub (V.app H η) Q) (k₀ : V.mem K (V.app H η)) :
    V.Map E (V.power K) (V.power I) := by
  obtain ⟨P,B,p,b,m⟩ := r.total
  rw [p.inRank v t k₀] at m
  exact fixedMapUp (fun _ w => (V.laws.power_spec _ _).mpr ((b _).mp w).2) m

theorem subtreeOwner.raise (s' : subtreeOwner V Q k ℓ I K Z P E F)
    (v : levels V η H) (h : Inaccessible V η) (t : V.sub (V.app H η) Q)
    (m : V.mem k η) (v' : levels V σ H') (y : Inaccessible V σ) (u : V.mem ℓ σ) :
    subtreeOwner V (V.app H' σ) k ℓ I K Z P E F ∧
    V.Map E (V.power K) (V.power I) ∧ V.Map F (V.power Z) (V.power P) := by
  have k₀ := tuplesLow v h m (fun x => (s'.tuples x).mp)
  have a := s'.unary.raise v t k₀
  have b := s'.binary.raise v t (column_product h v k₀ k₀ s'.src)
  have l := y.1.1.1 _ u _ s'.less
  have ord := v'.ordinals y.1.1 (at_top _ _)
  have c := tuplesLow v' y l (fun x => (s'.tuples x).mp)
  have d := tuplesLow (K:=I) v' y u (fun x hx =>
    (subtreeTuples.distinct.mpr ((s'.labels x).mp hx)).1)
  have g := column_product y v' c c s'.src
  have e := column_product y v' d d s'.dst
  have tr := v'.trans y.1.1 (at_top _ _)
  exact ⟨⟨ord _ l,ord _ u,s'.less,s'.labels,s'.tuples,s'.src,s'.dst,
    (earlierTable.rank y v' c d a).table tr c d
      (rank_map_mem y v' (rank_power_mem y v' c) (rank_power_mem y v' d) a),
    (earlierTable.rank y v' g e b).table tr g e
      (rank_map_mem y v' (rank_power_mem y v' g) (rank_power_mem y v' e) b)⟩,a,b⟩


end IU13B2.Dyadic.InternalTree.Loom

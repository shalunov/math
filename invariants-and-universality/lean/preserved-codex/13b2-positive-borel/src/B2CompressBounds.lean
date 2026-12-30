import B2CompressRanked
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



theorem rankedRoster.equation (h : rankedRoster V A I K E F W R α r T p)
    (u : V.mem x W) (z : V.obj) :
    V.mem z (V.app p x) ↔
      ∃ y, V.mem y W ∧ ShortExtenderRead V F y x false ∧ V.app p y = z := by
  rw [h.collapse.2.2.2 _ _ (h.collapse.2.1.map.2 _ u).2]
  constructor
  · rintro ⟨y,l,e,t⟩
    exact ⟨_,l,(h.edges.2 _ _ l u).mp e,map_at h.collapse.2.1.map t⟩
  rintro ⟨y,l,e,rfl⟩
  exact ⟨_,l,(h.edges.2 _ _ l u).mpr e,(h.collapse.2.1.map.2 _ l).2⟩

theorem rankedRoster.trans (h : rankedRoster V A I K E F W R α r T p) :
    V.isTrans T := by
  intro a ha z b
  obtain ⟨x,t,rfl⟩ := h.onto _ ha
  obtain ⟨y,m,_,rfl⟩ := (h.equation t _).mp b
  exact (h.collapse.2.1.map.2 _ m).1

theorem rankedRoster.small (s' : rankedRoster V A I K E F W R α r T p)
    (h : Inaccessible V δ) (v : levels V δ H)
    (a : V.mem A (V.app H δ)) (i : V.mem I (V.app H δ)) :
    V.mem W (V.app H δ) ∧ V.mem R (V.app H δ) ∧ V.mem α (V.app H δ) ∧
    V.mem r (V.app H δ) ∧ V.mem T (V.app H δ) ∧ V.mem p (V.app H δ) := by
  obtain ⟨D,d⟩ := V.cartesian A I
  have w : V.mem W (V.app H δ) := by
    apply rank_subset_mem v (column_product h v a i d)
    intro x b
    obtain ⟨f,z,e,l,m⟩ := s'.reps.1 _ b
    exact (d _).mpr ⟨_,_,l,m,e⟩
  obtain ⟨B,b⟩ := V.cartesian W W
  have u := fixedHeight h v w s'.ordinal s'.rank s'.ontoRank
  have t := rank_mem_of_small_transitive_onto h v (rank_member_small h v w)
    s'.collapse.2.1.map s'.onto s'.trans
  exact ⟨w,rank_subset_mem v (column_product h v w w b)
      (fun x y => (b x).mpr (s'.edges.1 x y)),u,rank_map_mem h v w u s'.rank,t,
    rank_map_mem h v w t s'.collapse.2.1.map⟩


end IU13B2.Dyadic.InternalTree.Loom

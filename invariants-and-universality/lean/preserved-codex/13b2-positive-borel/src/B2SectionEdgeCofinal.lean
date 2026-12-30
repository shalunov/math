import B2SectionEdgeReject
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


def rootCover (V : ZFCModel.{0}) (L J H κ n : V.obj) :=
  ∀ Y, V.atPair L n Y → ∀ z, V.mem z Y → ∃ g b A B,
    StageArrow V J V.empty n g ∧ V.mem b κ ∧ V.atPair H b A ∧ V.atPair g A B ∧ V.mem z B

theorem fixedFrame.coversAt (r : fixedFrame V L I J U F)
    (v : IU13B1.Large.levels V κ H) (x : V.app L V.empty = V.app H κ)
    (nw : V.mem n V.omega) :
    rootCover V L J H κ n ↔ ∀ z, V.mem z (V.app L n) →
      ∃ g b, StageArrow V J V.empty n g ∧ V.mem b κ ∧ V.mem z (V.app g (V.app H b)) := by
  have w := V.laws.infinity.1.1
  have hm := v.1.choose_spec
  have key {b g} (a : StageArrow V J V.empty n g) (m : V.mem b κ) :=
    (r.diagram.admissible _ _ _ w nw (r.root _ nw) a).1.2 _
      (show V.mem (V.app H b) (V.app L V.empty) by rw [x];exact column_level v m)
  constructor
  · intro q z zm
    obtain ⟨g,b,A,B,ar,m,a,p,d⟩ := q _ (r.levels.2 _ nw).2 _ zm
    rw [← map_at hm a] at p
    rw [← map_at (r.diagram.admissible _ _ _ w nw (r.root _ nw) ar).1 p] at d
    exact ⟨g,b,ar,m,d⟩
  intro q Y ym z zm
  rw [← map_at r.levels ym] at zm
  obtain ⟨g,b,ar,m,d⟩ := q z zm
  exact ⟨_,_,_,_,ar,m,(hm.2 _ (below_top m)).2,(key ar m).2,d⟩

theorem fixedFrame.coversRoot (r : fixedFrame V L I J U F)
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L V.empty = V.app H κ) :
    rootCover V L J H κ V.empty := by
  have w := V.laws.infinity.1.1
  apply (r.coversAt v x w).mpr
  intro z zm
  rw [x] at zm
  obtain ⟨b,m,p⟩ := (v.2 _ (at_top _ _) _).mp (rank_pair_mem h v zm zm)
  obtain ⟨g,t⟩ := r.diagram.arrow _ _ w w (.inl rfl)
  refine ⟨_,_,t,m,?_⟩
  rw [fixedReflexive r.diagram w t (V.app H b) (by rw [x];exact column_level v m)]
  exact p _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))

end IU13B2.Dyadic.InternalTree.Loom

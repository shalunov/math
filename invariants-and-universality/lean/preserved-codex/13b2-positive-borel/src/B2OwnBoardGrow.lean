import B2OwnBoardPoint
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}

theorem recordAdd.map (h : V.Map M₁ n P) (m : V.mem x P) :
    V.Map (recordAdd V M₁ n x) (V.succ n) P := by
  apply LevyGraph.map
  constructor
  · intro t w
    rcases (V.adjoin_iff _ _ _).mp w with q|rfl
    · obtain ⟨i,l,rfl⟩ := h.1 _ q
      exact ⟨_,_,below_top l,(h.2 _ l).1,rfl⟩
    exact ⟨_,_,at_top _ _,m,rfl⟩
  intro i w
  rcases (V.mem_succ _ _).mp w with l|rfl
  · refine ⟨_,(h.2 _ l).1,recordAdd.read.mpr (.inl (h.2 _ l).2),?_⟩
    intro y u
    rcases recordAdd.read.mp u with r|⟨rfl,_⟩
    · exact (map_at h r).symm
    exact (IU16410.not_self V _ l).elim
  refine ⟨_,m,recordAdd.read.mpr (.inr ⟨rfl,rfl⟩),?_⟩
  intro y u
  rcases recordAdd.read.mp u with v|z
  · exact (IU16410.not_self V _ (pair_domain h v).1).elim
  exact z.2

theorem recordAdd.member (t : V.isTrans P) (c : chartInsert V P)
    (o : V.mem V.omega P) (a : V.mem M₁ P) (b : V.mem n P) (m : V.mem x P) :
    V.mem (recordAdd V M₁ n x) P :=
  c.value t a (c.pairs t o _ _ b m)

theorem recordAdd.before (h : V.Map M₁ n P) (m : V.mem x P) (w : V.mem i n) :
    V.app (recordAdd V M₁ n x) i = V.app M₁ i :=
  map_at (recordAdd.map h m) (recordAdd.read.mpr (.inl (h.2 _ w).2))

theorem recordAdd.last (h : V.Map M₁ n P) (m : V.mem x P) :
    V.app (recordAdd V M₁ n x) n = x :=
  map_at (recordAdd.map h m) (recordAdd.read.mpr (.inr ⟨rfl,rfl⟩))

end IU13B2.Dyadic.InternalTree.Loom

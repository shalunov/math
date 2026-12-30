import B2OwnWordBuild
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


def digitWord (V : ZFCModel.{0}) (κ γ n z : V.obj) :=
  risingTuple V n κ z ∧ ∀ t i, V.atPair z t i → V.mem γ i ∧ shiftClosed V i

theorem digitWord.form (V : ZFCModel.{0}) (κ γ n z : Nat) :
    V.D (fun s => digitWord V (s κ) (s γ) (s n) (s z)) := by
  have r : ∀ n κ z : Nat, V.D (fun s => risingTuple V (s n) (s κ) (s z)) := by
    intro a b c
    refine ZFCModel.D.congr (P := fun s => V.Map (s c) (s a) (s b) ∧
      ∀ i j x y, V.atPair (s c) i x → V.atPair (s c) j y → V.mem i j → V.mem x y)
      (by sets16410) ?_
    intro s
    constructor
    · exact fun h => ⟨h.1,fun _ _ i j => h.2 _ _ _ _ (h.1.2 _ i).2 (h.1.2 _ j).2⟩
    rintro ⟨m,u⟩
    refine ⟨m,?_⟩
    intro i j x y l r d
    rw [← map_at m l,← map_at m r]
    exact u _ _ (pair_domain m l).1 (pair_domain m r).1 d
  unfold digitWord
  apply ZFCModel.D.both
  · apply r
  unfold shiftClosed shiftGraph shiftRow
  sets16410

theorem digitWord.before (p : digitWord V κ γ n z) (d : V.mem x γ) (o : V.Ordinal κ) (nw : V.mem n V.omega)
    (h : indexTape V κ V.empty x n z H) :
    ∀ k, V.mem k V.omega → V.mem k n → V.mem (V.app H k) (V.app z k) := by
  suffices t : ∀ k, V.mem k V.omega → V.mem k n → ∀ b i,
      V.atPair H k b → V.atPair z k i → V.mem b i from
    fun k w u => t k w u _ _ (h.map.2 _ (below_top u)).2 (p.1.1.2 _ u).2
  refine V.induct (push n (push H (V.env z))) (fun s =>
    V.mem (s 0) (s 1) → ∀ b i, V.atPair (s 2) (s 0) b → V.atPair (s 3) (s 0) i → V.mem b i)
    (by sets16410) ?_ ?_
  · intro _ b i q r
    change V.atPair H V.empty b at q
    change V.atPair z V.empty i at r
    rw [(map_at h.map q).symm.trans (map_at h.map h.2.1)]
    exact o.2.1 _ (pair_domain p.1.1 r).2 _ (p.2 _ _ r).1 _ d
  intro k w a b y i q r
  change V.mem (V.succ k) n at b
  change V.atPair H (V.succ k) y at q
  change V.atPair z (V.succ k) i at r
  have m := (ord_mem V.omega_ord nw).1 _ b _ (at_top _ _)
  have u := p.1.1.2 _ m
  have t := h.map.2 _ (below_top m)
  obtain ⟨f,g⟩ := h.2.2 _ m _ rfl _ _ _ u.2 t.2 q
  have ii := (pair_domain p.1.1 r).2
  have v : V.mem (V.app z k) i := by
    rw [← map_at p.1.1 r]
    exact p.1.2 _ _ m b (at_top _ _)
  obtain ⟨_,l,_,e⟩ := (p.2 _ _ r).2 _ v _ (o.2.1 _ ii _ v _ (a m _ _ t.2 u.2))
  exact (g.unique e (ord_mem o t.1)).symm ▸ l

end IU13B2.Dyadic.InternalTree.Loom

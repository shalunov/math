import B2FilteredDescent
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

def firstViolation (V : ZFCModel.{0}) (F I J Q n : V.obj) :=
  V.mem n V.omega ∧ ¬ V.atPair Q (V.app F (V.app I n)) (V.app J n) ∧
    ∀ i, V.mem i n → V.atPair Q (V.app F (V.app I i)) (V.app J i)

theorem firstViolation.pick (a : V.Map F V.omega D) (b : V.Map I V.omega V.omega)
    (c : V.Map J V.omega D)
    (bad : ¬∀ i, V.mem i V.omega → V.atPair Q (V.app F (V.app I i)) (V.app J i)) :
    ∃ n, firstViolation V F I J Q n := by
  obtain ⟨X,h⟩ := V.cut V.omega (push I (push F (push J (V.env Q))))
    (fun s => ∃ u v r, V.atPair (s 1) (s 0) u ∧ V.atPair (s 2) u v ∧
      V.atPair (s 3) (s 0) r ∧ ¬ V.atPair (s 4) v r) (by sets16410)
  change ∀ i, V.mem i X ↔ V.mem i V.omega ∧ ∃ u v r, V.atPair I i u ∧ V.atPair F u v ∧
    V.atPair J i r ∧ ¬ V.atPair Q v r at h
  have eq : ∀ i, V.mem i X ↔ V.mem i V.omega ∧ ¬V.atPair Q (V.app F (V.app I i)) (V.app J i) := by
    intro i
    rw [h]
    apply and_congr_right
    intro w
    constructor
    · rintro ⟨_,_,_,p,t,u,e⟩
      rw [map_at b p,map_at a t,map_at c u]
      exact e
    exact fun z => ⟨_,_,_,(b.2 _ w).2,(a.2 _ (b.2 _ w).1).2,(c.2 _ w).2,z⟩
  have ne : X ≠ V.empty := by
    intro x
    apply bad
    intro i y
    by_contra no
    exact V.laws.empty_spec i (x ▸ (eq i).mpr ⟨y,no⟩)
  obtain ⟨i,m,k⟩ := V.laws.foundation X ne
  obtain ⟨w,l⟩ := (eq _).mp m
  exact ⟨i,w,l,fun j v => Classical.byContradiction fun u =>
    k j v ((eq j).mpr ⟨V.omega_ord.1 _ w _ v,u⟩)⟩


end IU13B2.Dyadic.InternalTree.Loom

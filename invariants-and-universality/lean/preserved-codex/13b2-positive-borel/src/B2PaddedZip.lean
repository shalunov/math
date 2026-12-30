import B2PaddedUnique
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


def spliced (V : ZFCModel.{0}) (Z J F L R : V.obj) :=
  ∀ i, V.mem i V.omega →
    V.app F (V.app Z i) = V.app L i ∧ V.app F (V.app J i) = V.app R i

theorem roundClock.zip (p : roundClock V T Z J) (l : V.Map L V.omega U) (r : V.Map R V.omega U)
    (e : ∀ i, V.mem i V.omega → ¬V.mem i T → V.app L i = V.app R i) :
    ∃ F, V.Map F V.omega U ∧ spliced V Z J F L R := by
  obtain ⟨_,t⟩ := V.relate V.omega U (push V.omega (push Z (push J (push L (V.env R)))))
    (fun q => ∃ i, V.mem i (q 2) ∧
      ((V.atPair (q 3) i (q 0) ∧ V.atPair (q 5) i (q 1)) ∨
        (V.atPair (q 4) i (q 0) ∧ V.atPair (q 6) i (q 1)))) (by sets16410)
  change V.Rel V.omega U _ (fun k y => ∃ i, V.mem i V.omega ∧
    ((V.atPair Z i k ∧ V.atPair L i y) ∨ (V.atPair J i k ∧ V.atPair R i y))) at t
  obtain ⟨F,m,v⟩ := select t (by
    intro k w
    obtain ⟨i,b,rfl|rfl⟩ := p.cover _ w
    · exact ⟨_,(l.2 _ b).1,_,b,.inl ⟨(p.base.2 _ b).2,(l.2 _ b).2⟩⟩
    exact ⟨_,(r.2 _ b).1,_,b,.inr ⟨(p.mark.2 _ b).2,(r.2 _ b).2⟩⟩)
  refine ⟨F,m,?_⟩
  intro i w
  constructor
  · obtain ⟨j,g,⟨a,b⟩|⟨a,b⟩⟩ := v _ (p.base.2 _ w).1
    · obtain rfl := p.unique w g (.inl rfl) (.inl (map_at p.base a).symm)
      exact (map_at l b).symm
    obtain rfl := p.unique w g (.inl rfl) (.inr (map_at p.mark a).symm)
    rw [e _ w (fun h => p.separate w h (map_at p.mark a).symm)]
    exact (map_at r b).symm
  obtain ⟨j,g,⟨a,b⟩|⟨a,b⟩⟩ := v _ (p.mark.2 _ w).1
  · obtain rfl := p.unique w g (.inr rfl) (.inl (map_at p.base a).symm)
    rw [← e _ w (fun h => p.separate w h (map_at p.base a))]
    exact (map_at l b).symm
  obtain rfl := p.unique w g (.inr rfl) (.inr (map_at p.mark a).symm)
  exact (map_at r b).symm

theorem spliced.next (h : spliced V Z J F L R) (p : roundClock V T Z J)
    (u : V.mem i V.omega) : V.app F (V.succ (V.app J i)) = V.app L (V.succ i) := by
  rw [← p.back _ u]
  exact (h _ (V.laws.infinity.1.2 _ u)).1

theorem spliced.start (h : spliced V Z J F L R) (p : roundClock V T Z J) :
    V.app F V.empty = V.app L V.empty := by
  have b := (h _ V.laws.infinity.1.1).1
  rwa [p.start] at b

end IU13B2.Dyadic.InternalTree.Loom

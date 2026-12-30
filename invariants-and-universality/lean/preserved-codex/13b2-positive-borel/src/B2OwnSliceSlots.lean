import B2OwnSliceBuild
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


theorem markedRoom.low (d : markedRoom V B X s K) (q : omegaOneGood V κ)
    (h : Inaccessible V κ) (v : levels V κ H) (u : V.sub X (V.app H κ))
    (l : V.mem γ κ) : ∃ β, V.mem β κ ∧ V.mem γ β ∧ ∀ i, V.mem (s i) (V.app H β) := by
  have z (n : Nat) : ∃ β, V.mem β κ ∧ V.mem γ β ∧ ∀ i < n, V.mem (s i) (V.app H β) := by
    induction n with
    | zero =>
      obtain ⟨β,a,b,_⟩ := q.upper h l l
      exact ⟨_,a,b,fun i p => (Nat.not_lt_zero i p).elim⟩
    | succ n ih =>
      obtain ⟨β,a,b,p⟩ := ih
      obtain ⟨i,e,w⟩ := (v.2 _ (at_top _ _) _).mp (u _ (d.domain.slots n))
      obtain ⟨j,r,m,y⟩ := q.upper h a e
      refine ⟨_,r,(ord_mem h.1.1 r).1 _ m _ b,?_⟩
      intro k g
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ g) with f|rfl
      · exact v.mono h.1.1 (below_top r) m _ (p k f)
      exact (v.2 _ (below_top r) _).mpr ⟨_,y,w⟩
  obtain ⟨β,a,b,p⟩ := z 12
  refine ⟨β,a,b,?_⟩
  intro i
  by_cases f : i < 12
  · exact p i f
  rw [show i = (i-12)+12 by omega,d.grammar.tail,←d.grammar.zero]
  exact p 2 (by decide)

theorem rankOrdered (h : Inaccessible V κ) (v : levels V κ H) :
    orderedClosed V (V.app H κ) :=
  fun x y a b => ((rankModel h v).ordered ⟨x,a⟩ ⟨y,b⟩).property

end IU13B2.Dyadic.InternalTree.Loom

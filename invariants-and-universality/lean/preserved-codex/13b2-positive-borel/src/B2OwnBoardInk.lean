import B2OwnBoardReturn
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


theorem inkStep.drop (i : inkStep V n x x₁) (w : V.sub x n) :
    x₁ = x ∨ x₁ = V.adjoin x n := by
  by_cases s : V.mem n x₁
  · right
    apply V.laws.ext
    intro j
    rw [V.adjoin_iff]
    constructor
    · intro a
      rcases (V.mem_succ _ _).mp (i.2 _ a) with l|rfl
      · exact .inl ((i.1 _ l).mpr a)
      exact .inr rfl
    rintro (p|rfl)
    · exact (i.1 _ (w _ p)).mp p
    exact s
  left
  apply V.laws.ext
  intro j
  refine ⟨fun a => ?_,fun p => (i.1 _ (w _ p)).mp p⟩
  rcases (V.mem_succ _ _).mp (i.2 _ a) with l|rfl
  · exact (i.1 _ l).mpr a
  exact (s a).elim

theorem inkStep.member (i : inkStep V n x x₁) (w : V.sub x n)
    (t : V.isTrans P) (h : chartBase V P) (a : V.mem x P) (b : V.mem n P) : V.mem x₁ P := by
  rcases i.drop w with rfl|rfl
  · exact a
  exact h.insert.value t a b

theorem inkStep.moves (w : V.sub x n) :
    inkStep V n x x ∧ inkStep V n x (V.adjoin x n) := by
  refine ⟨⟨fun _ _ => Iff.rfl,fun _ r => below_top (w _ r)⟩,⟨?_,?_⟩⟩
  · intro i l
    rw [V.adjoin_iff,or_iff_left (show i ≠ n from fun e => IU16410.not_self V n (e ▸ l))]
  intro i l
  rcases (V.adjoin_iff _ _ _).mp l with v|rfl
  · exact below_top (w _ v)
  exact at_top _ _

end IU13B2.Dyadic.InternalTree.Loom

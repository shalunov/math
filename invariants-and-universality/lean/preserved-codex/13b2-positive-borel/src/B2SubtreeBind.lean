import B2SubtreeSyntax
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


theorem innerEmbedding.bind (e : innerEmbedding V A B f) (φ : Formula) (n : Nat)
    (s : Nat → V.obj) (w : ∀ i, V.mem (s i) A) :
    subtreeLaw V A B f φ n s (V.app f ∘ s) := by
  induction n generalizing s with
  | zero => exact e.truth φ s w
  | succ n ih =>
    intro x y r
    have h := (pair_domain e.map r).1
    rw [← map_at e.map r]
    have a : push (V.app f x) (V.app f ∘ s) = V.app f ∘ push x s := by
      funext k
      cases k <;> rfl
    rw [a]
    exact ih _ (by rintro (_|i); exact h; exact w i)

theorem subtreeLaw.apply {φ : Formula} (n : Nat)
    (r q : Nat → V.obj) (h : subtreeLaw V A B f φ n r q)
    (w : ∀ i, i < n → V.atPair f (s i) (t i)) :
    ∃ a b, (∀ i, i < n → a i = s i ∧ b i = t i) ∧
      (∀ i, a (n+i) = r i ∧ b (n+i) = q i) ∧
      (innerTruth V A φ a ↔ innerTruth V B φ b) := by
  induction n generalizing r q with
  | zero => exact ⟨r,q,fun i z => (Nat.not_lt_zero i z).elim,by simp,h⟩
  | succ n ih =>
    obtain ⟨a,b,e,v,l⟩ := ih _ _ (h _ _ (w n (Nat.lt_succ_self _))) (fun i u => w i (by omega))
    refine ⟨a,b,?_,?_,l⟩
    · intro i u
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl|u'
      · exact v 0
      exact e _ u'
    intro i
    rw [show n+1+i = n+(i+1) by omega]
    exact v (i+1)

end IU13B2.Dyadic.InternalTree.Loom

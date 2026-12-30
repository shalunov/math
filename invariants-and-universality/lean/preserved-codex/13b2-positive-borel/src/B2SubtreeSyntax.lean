import B2SubtreeAlternatives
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


/-- Truth in an arbitrary member of a transitive model, with the
    assignment taken from explicitly indexed environment slots. -/
theorem subtreeTruth (V : ZFCModel.{0}) (φ : Formula) (k : Nat) (r : Nat → Nat) :
    relativeTicket V (fun _ s => innerTruth V (s k) φ (s ∘ r)) := by
  induction φ generalizing k r with
  | bot =>
    exact ⟨.bot,fun _ _ _ _ => Iff.rfl⟩
  | eq i j => exact relativeTicket.eq V (r i) (r j)
  | mem i j => exact relativeTicket.mem V (r i) (r j)
  | imp _ _ p q => exact (p k r).imp (q k r)
  | all φ p =>
    simp only [innerTruth,sharpClassSat]
    apply relativeTicket.inside
    refine (p (k+1) (push 0 (fun i => r i + 1))).congr ?_
    intro U s
    have t : s ∘ push 0 (fun i => r i + 1) = push (s 0) ((fun i => s (i+1)) ∘ r) := by
      funext i
      cases i <;> rfl
    rw [t]

/-- Bind pairs from the graph, so that the shifted test runs over all
    arguments of the moved source, not just images of old arguments. -/
def subtreeLaw (V : ZFCModel.{0}) (A B f : V.obj) (φ : Formula) :
    Nat → (Nat → V.obj) → (Nat → V.obj) → Prop
  | 0, s, t => (innerTruth V A φ s ↔ innerTruth V B φ t)
  | n+1, s, t => ∀ x y, V.atPair f x y → subtreeLaw V A B f φ n (push x s) (push y t)

theorem subtreeLaw.ticket (V : ZFCModel.{0}) (φ : Formula) (n i j k : Nat) (r q : Nat → Nat) :
    relativeTicket V (fun _ s => subtreeLaw V (s i) (s j) (s k) φ n (s ∘ r) (s ∘ q)) := by
  induction n generalizing i j k r q with
  | zero => exact (subtreeTruth V φ i r).iff (subtreeTruth V φ j q)
  | succ n p =>
    simp only [subtreeLaw]
    apply relativeTicket.eachEdge
    refine (p (i+2) (j+2) (k+2) (push 1 (fun i => r i+2)) (push 0 (fun i => q i+2))).congr ?_
    intro U s
    have e (a : Nat) (r : Nat → Nat) :
        s ∘ push a (fun i => r i+2) = push (s a) ((fun i => s (i+1+1)) ∘ r) := by
      funext i
      cases i <;> rfl
    rw [e,e]

end IU13B2.Dyadic.InternalTree.Loom

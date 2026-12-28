import TreeNames
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
namespace SyntaxAll

theorem binaryF (i j k l : Nat) : Uniform (fun M s =>
    BinaryNames.Row M (s i) (s j) (s k) (s l)) := by
  apply change (P₀ := fun M s => ∃ y, y = M.ordered (s k) (s l) ∧ M.atPair (s i) (s j) y)
  · packetFO
  intro M s
  exact ⟨fun ⟨_,e,h⟩ => by rw [e] at h; exact h,fun h => ⟨_,rfl,h⟩⟩

theorem bisF (k i j l : Nat) : Uniform (fun M s => Bisim M (s k) (s i) (s j) (s l)) := by
  unfold Bisim IU11121.Extension.Step Reads
  repeat first | apply binaryF | apply entryF | apply con | apply exF | apply allF | apply toF

theorem belongsF (k i j l : Nat) : Uniform (fun M s => Belongs M (s k) (s i) (s j) (s l)) := by
  unfold Belongs Reads
  repeat first | apply bisF | apply entryF | apply con | apply exF

theorem interpretationF (φ : Formula) (E p : Nat) (ι : Nat → Nat) :
    Uniform (fun M s => Interpret M (s E) (fun i => s (ι i)) φ (s p)) := by
  induction φ generalizing E p ι with
  | eq i j => exact bisF E p (ι i) (ι j)
  | mem i j => exact belongsF E p (ι i) (ι j)
  | bot => exact ⟨.bot,fun _ _ => Iff.rfl⟩
  | imp a b ih jh =>
    simp only [Interpret]
    apply allF
    apply toF (entryF (E+1) 0 (p+1))
    apply toF (ih (E+1) 0 (fun i => ι i+1))
    apply exF
    exact con (entryF (E+2) 0 1) (jh (E+2) 0 (fun i => ι i+2))
  | all a ih =>
    simp only [Interpret]
    apply allF
    apply allF
    apply toF (entryF (E+2) 0 (p+2))
    apply exF
    apply con (entryF (E+3) 0 1)
    apply change (ih (E+3) 0 (fun | 0 => 2 | i+1 => ι i+3))
    intro M s
    have eq : (fun i => s ((fun | 0 => 2 | i+1 => ι i+3) i)) =
        push (s 2) (fun i => s (ι i+3)) := by funext i; cases i <;> rfl
    rw [eq]

theorem argF (φ : Formula) (E p w o z : Nat) :
    Uniform (fun M s => Interpret M (s E) (Arg M (s w) (s o) (s z)) φ (s p)) := by
  apply change (interpretationF φ E p (fun | 0 => w | 1 => o | _ => z))
  intro M s
  have eq : (fun i => s ((fun | 0 => w | 1 => o | _ => z) i)) =
      Arg M (s w) (s o) (s z) := by funext i; rcases i with _|(_|_) <;> rfl
  rw [eq]

theorem mixF (φ : Formula) (P E o z R : Nat) :
    Uniform (fun M s => Mixed M φ (s P) (s E) (s o) (s z) (s R)) := by
  unfold Mixed CandidateNames MixEntry
  repeat first | apply argF | apply memF | apply entryF | apply pairF | apply cond | apply con
               | apply exF | apply allF | apply toF

theorem checkedF (i j k : Nat) :
    Uniform (fun M s => Checked M (s i) (s j) (s k)) := by
  unfold Checked Labels
  packetFO
end SyntaxAll

end IU13B2.Dyadic.InternalTree

import B2OrdinalSlot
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

def rawRankRow (M : Presentation O) (γ T b r s w : V.obj) :=
  sharpForceFrame M r (push s (thresholdEnv V.omega γ T
    (twiceUnion V T) (twiceUnion V (twiceUnion V T)) (entryBank V T)
    V.empty b (readBank V T w) V.empty w))

def readMode (i : Nat) : Bool := decide (4 ≤ i ∧ i ≠ 11)

def rankSlot (i : Nat) : Formula :=
  if i = 13 then thresholdSlot else labelSlot i (readMode i)

def liftsRank (V : ZFCModel.{0}) (B : V.obj) (s t : Nat → V.obj) :=
  ∀ i, sharpLiteralConstructible V B (t i) ∧ sharpSat V B (push (t i) s) (rankSlot i)

theorem liftsRank.fixed (h : liftsRank V B s t) (sc : ∀ n, sharpLiteralConstructible V B (s n))
    (k : Nat) (m : k ≠ 13) (d : readMode k = false) : t k = s k := by
  obtain ⟨a,b⟩ := h k
  rw [rankSlot,ite_eq_right m,d] at b
  exact (labelSlot.iff k false sc a).mp b

theorem liftsRank.check (h : liftsRank V B s t) (sc : ∀ n, sharpLiteralConstructible V B (s n))
    (k : Nat) (m : k ≠ 13) (d : readMode k = true) :
    properLabel V B (s 1) (s k) (t k) true := by
  obtain ⟨a,b⟩ := h k
  rw [rankSlot,ite_eq_right m,d] at b
  exact (labelSlot.iff k true sc a).mp b

theorem liftsRank.make (M : Presentation O) (pc : s 1 = M.carrier)
    (sc : ∀ n, sharpLiteralConstructible V B (s n)) (o : V.Ordinal θ) :
    ∃ t, liftsRank V B s t ∧ properLabel V B M.carrier θ (t 13) true := by
  have p : sharpLiteralConstructible V B M.carrier := pc ▸ sc 1
  obtain ⟨u,i,b⟩ := properLabel.exists (M := M) true p (sharp_literal_constructible_all_ordinals V B o)
  obtain ⟨f,z⟩ := validLift.exists (M := M) readMode p sc
  refine ⟨fun k => if k = 13 then u else f k,?_,b⟩
  intro k
  by_cases k' : k = 13
  · subst k
    exact ⟨i,(thresholdSlot.spec sc i).mpr ⟨θ,o,by rw [pc]; exact b⟩⟩
  simp only [rankSlot,ite_eq_right k']
  exact ⟨(z k).1,(labelSlot.iff k _ sc (z k).1).mpr (by rw [pc]; exact (z k).2)⟩

theorem liftsRank.ordinal (h : liftsRank V B s t) (sc : ∀ n, sharpLiteralConstructible V B (s n)) :
    ∃ θ, V.Ordinal θ ∧ properLabel V B (s 1) θ (t 13) true :=
  (thresholdSlot.spec sc (h 13).1).mp (h 13).2


end IU13B2.Dyadic.InternalTree.Loom

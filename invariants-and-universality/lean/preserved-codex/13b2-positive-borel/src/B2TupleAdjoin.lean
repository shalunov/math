import B2TupleRanges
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

variable {C : V.obj} {𝓖 : SharpTruthFrame V U B}

def adjoinGuard : SharpBoundedFormula :=
  (SharpBoundedFormula.allMem 0 ((SharpBoundedFormula.mem 0 2).or (.eq 0 3))).and
    ((sharpBSub 1 0).and (.mem 2 0))

theorem adjoinGuard.sat (s : Nat → V.obj) :
    adjoinGuard.sat V s ↔ s 0 = V.adjoin (s 1) (s 2) := by
  simp only [adjoinGuard,SharpBoundedFormula.sat_and,SharpBoundedFormula.sat,
    SharpBoundedFormula.sat_or,push]
  change ((∀ i, V.mem i (s 0) → V.mem i (s 1) ∨ i = s 2) ∧ V.sub (s 1) (s 0) ∧ V.mem (s 2) (s 0)) ↔ _
  constructor
  · rintro ⟨l,r,k⟩
    apply V.laws.ext
    intro i
    rw [V.adjoin_iff]
    exact ⟨l i,fun q => q.elim (r i) (fun e => e.symm ▸ k)⟩
  intro e
  rw [e]
  exact ⟨fun i => (V.adjoin_iff _ _ i).mp,fun i q => (V.adjoin_iff _ _ i).mpr (.inl q),
    (V.adjoin_iff _ _ _).mpr (.inr rfl)⟩

theorem inside_adjoin (el : classElementary V.mem (fun x => V.mem x U)
    (sharpLiteralConstructible V B)) (ax : V.mem a U) (bx : V.mem b U) :
    V.mem (V.adjoin a b) U := by
  let s := push a (V.env b)
  have si : ∀ n, V.mem (s n) U := rowIn.push (ℐ := fun x => V.mem x U) ax (fun _ => bx)
  have sc : ∀ n, sharpLiteralConstructible V B (s n) := fun n => el.1 _ (si n)
  have eq (x) (m : sharpLiteralConstructible V B x) :
      sharpSat V B (push x s) adjoinGuard.compile ↔ x = V.adjoin a b :=
    (sharp_sat_bounded _ _ (rowIn.push m sc)).trans (adjoinGuard.sat _)
  have l : sharpLiteralConstructible V B (V.adjoin a b) :=
    sharp_marked_union (sharp_marked_pair (el.1 _ ax) (sharp_marked_pair (el.1 _ bx) (el.1 _ bx)))
  have p := (el.2 s si (sharpFEx adjoinGuard.compile)).mpr
    ((sharp_sat_exist s _).mpr ⟨_,l,(eq _ l).mpr rfl⟩)
  obtain ⟨x,h,w⟩ := (sharp_sat_exist_class _ _ _ _).mp p
  have z := (eq x (el.1 _ h)).mp ((el.2 _ (rowIn.push (ℐ := fun x => V.mem x U) h si) _).mp w)
  exact z ▸ h


end IU13B2.Dyadic.InternalTree.Loom

import B2WordDecoder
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

variable {ℛ₀ : V.obj → V.obj → Prop} {l l' : Nat}

def movesAt (V : ZFCModel.{0}) (B : V.obj) (R : V.obj → V.obj → Prop)
    (l : Nat) (x y : V.obj) :=
  sharpLiteralConstructible V B x ∧ sharpLiteralConstructible V B y ∧ markedStep V B R l x y

theorem fixedAt.moves (h : fixedAt V B ℛ₀ l x) : movesAt V B ℛ₀ l x x := ⟨h.1,h.1,h.2⟩

theorem movesAt.grow (h : movesAt V B ℛ₀ l x y) (p : l ≤ l') :
    movesAt V B ℛ₀ l' x y := ⟨h.1,h.2.1,h.2.2.grow h.1 h.2.1 p⟩

theorem movesAt.cons (h : movesAt V B ℛ₀ l x y)
    (r : ∀ n, movesAt V B ℛ₀ l (s n) (t n)) (n : Nat) :
    movesAt V B ℛ₀ l (push x s n) (push y t n) := by
  cases n with
  | zero => exact h
  | succ n => exact r n

theorem movesAt.result {d : Formula}
    (r : ∀ n, movesAt V B ℛ₀ l (s n) (t n))
    (u : markedDefines V B s d x) (v : markedDefines V B t d y) :
    movesAt V B ℛ₀ (l+1) x y :=
  ⟨u.1,v.1,show definedPair V B (markedStep V B ℛ₀ l) x y from
    ⟨s,t,d,fun i => (r i).2.2,u,v⟩⟩

theorem spelled.defines (p : V.Product V.omega m F) (g : V.Product V.omega κ γ)
    (pm : V.Map f n F) (q : V.Map z m κ) (u : V.Map w n ξ) (d : spelled V f z w)
    (sc : ∀ j, sharpLiteralConstructible V B (spellRow n V.omega m κ F γ f z j))
    (wc : sharpLiteralConstructible V B w) :
    markedDefines V B (spellRow n V.omega m κ F γ f z) (collectSlot spellCode.compile) w := by
  apply markedDefines.collects wc
  intro x b
  exact (d.decode p g pm q u x).trans (sharp_sat_bounded _ _ (rowIn.push b sc)).symm

theorem spelled.pair (p : V.Product V.omega m F) (g : V.Product V.omega κ γ)
    (pm : V.Map f n F) (q : V.Map z m κ) (q' : V.Map t₀ m κ) (u : V.Map w n ξ)
    (u' : V.Map v n ξ) (d : spelled V f z w) (d' : spelled V f t₀ v)
    (nw : fixedAt V B ℛ₀ 6 n) (ow : fixedAt V B ℛ₀ 0 V.omega)
    (mw : fixedAt V B ℛ₀ 0 m) (kw : fixedAt V B ℛ₀ 0 κ)
    (fw : fixedAt V B ℛ₀ 6 f) (b : movesAt V B ℛ₀ 6 z t₀)
    (wc : sharpLiteralConstructible V B w) (vc : sharpLiteralConstructible V B v) :
    movesAt V B ℛ₀ 7 w v := by
  have gw := (ow.product kw g).grow (by decide : 1 ≤ 6)
  have tw := (ow.product mw p).grow (by decide : 1 ≤ 6)
  have up {x} (h : fixedAt V B ℛ₀ 0 x) := (h.grow (by decide : 0 ≤ 6)).moves
  have r : ∀ j, movesAt V B ℛ₀ 6 (spellRow n V.omega m κ F γ f z j)
      (spellRow n V.omega m κ F γ f t₀ j) :=
    nw.moves.cons ((up ow).cons ((up mw).cons ((up kw).cons
      (tw.moves.cons (gw.moves.cons (fw.moves.cons (fun _ => b)))))))
  exact movesAt.result r (d.defines p g pm q u (fun i => (r i).1) wc)
    (d'.defines p g pm q' u' (fun i => (r i).2.1) vc)


end IU13B2.Dyadic.InternalTree.Loom

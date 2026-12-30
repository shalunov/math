import B2IncreasingRange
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

abbrev syntaxFor (𝓖 : SharpTruthFrame V U B) (P : V.obj) :=
  sharpLiteralSyntax V P 𝓖.C 𝓖.EL 𝓖.ER 𝓖.ML 𝓖.MR 𝓖.Mk 𝓖.Fl 𝓖.Fr 𝓖.Bdy

def ticketNode (V : ZFCModel.{0}) (e k i : V.obj) := V.ordered (V.ordered e k) i

structure ticketProgram (V : ZFCModel.{0}) (P e k : V.obj) : Prop where
  data : V.Map e V.omega (V.power P)
  rank : V.Map k V.omega V.omega
  gr : sharpCodeGrammar V V.omega (sharpLiteralMasks V) e
  rk : sharpParserRanks V (sharpChildrenTags V) e k

theorem ticketProgram.node (p : ticketProgram V P e k) (syn : syntaxFor 𝓖 P)
    (iw : V.mem i V.omega) : V.mem (ticketNode V e k i) 𝓖.C :=
  (syn.2.1 _).mpr ⟨e,k,i,p.data,p.rank,iw,rfl,p.rk,p.gr⟩

structure rootedAt (V : ZFCModel.{0}) (e i C b : V.obj) : Prop where
  start : V.mem i C
  finite : V.mem b V.omega
  bounded : V.sub C b
  closed : ∀ t u v, V.mem u C → sharpTagAt V e t u v →
    V.mem t (sharpTag V 8) ∧ V.mem v b ∧ (V.mem t (sharpChildrenTags V) → V.mem v C)

theorem rootedAt.nat (h : rootedAt V e i C b) (u : V.mem x C) : V.mem x V.omega :=
  V.omega_ord.1 _ h.finite _ (h.bounded _ u)

theorem rootedAt.fresh (h : rootedAt V e i C b) (u : V.mem x C) :
    x ≠ b ∧ x ≠ V.succ b ∧ x ≠ V.succ (V.succ b) := by
  have a := h.bounded _ u
  have d := (V.mem_succ b x).mpr (.inl a)
  have g := (V.mem_succ (V.succ b) x).mpr (.inl d)
  exact ⟨fun e => not_self (e ▸ a : V.mem b b),
    fun e => not_self (e ▸ d : V.mem (V.succ b) (V.succ b)),
    fun e => not_self (e ▸ g : V.mem (V.succ (V.succ b)) (V.succ (V.succ b)))⟩

def patchTags (V : ZFCModel.{0}) (e C b c d i a z t₂ t₃ t₅ t₆ t₇ t x y : V.obj) : Prop :=
  V.mem x C ∧ sharpTagAt V e t x y ∨
  x = b ∧ (t = t₂ ∧ y = a ∨ t = t₃ ∧ y = z) ∨
  x = c ∧ (t = t₅ ∧ y = b ∨ t = t₆ ∧ y = i) ∨
  x = d ∧ t = t₇ ∧ y = i

abbrev patchAt (V : ZFCModel.{0}) (e C b i a : V.obj) :=
  patchTags V e C b (V.succ b) (V.succ (V.succ b)) i a V.empty
    (sharpTag V 2) (sharpTag V 3) (sharpTag V 5) (sharpTag V 6) (sharpTag V 7)


end IU13B2.Dyadic.InternalTree.Loom

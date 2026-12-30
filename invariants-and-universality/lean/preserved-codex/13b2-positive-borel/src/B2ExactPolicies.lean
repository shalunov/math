import B2LocalSigns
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

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

variable {V₀ E₁ E₂ o c' : V.obj}

variable {a' : actualAlphabet V δ} {G' D' T' U' γ' : N₀.obj}

variable {P' I' : a'.ext.obj}

def counterPolicies (V E : ZFCModel.{0}) (A B : V.obj → V.obj → Prop)
    (A' B' : E.obj → E.obj → Prop) :=
  (∀ X z D₀ D₁ b, playMachine V X z D₀ D₁ →
    ∃ x y u, V.mem x (C V) ∧ V.mem y (C V) ∧ gamePath V X z D₀ D₁ x u ∧
      playRead V true u b y ∧ A x y ∧ ¬ B x y) ∧
  ∀ X z D₀ D₁ b, playMachine E X z D₀ D₁ →
    ∃ x y u, E.mem x (C E) ∧ E.mem y (C E) ∧ gamePath E X z D₀ D₁ y u ∧
      playRead E false u b x ∧ B' x y ∧ ¬ A' x y

theorem opposed.policies {A B P Q : V.obj → V.obj → Prop}
    {A' B' P' Q' : N₀.obj → N₀.obj → Prop} (h : opposed V N₀ A B A' B')
    (k : ∀ x y, V.mem x (C V) → V.mem y (C V) → ¬ A x y → B x y → P x y ∧ ¬ Q x y)
    (l : ∀ x y, N₀.mem x (C N₀) → N₀.mem y (C N₀) → A' x y → ¬ B' x y → Q' x y ∧ ¬ P' x y) :
    counterPolicies V N₀ P Q P' Q' := by
  constructor
  · intro X z d e b m
    obtain ⟨f,a,p⟩ := m.strategy true b
    obtain ⟨x,u,r,s⟩ := h.1 f a
    obtain ⟨w,g,v⟩ := p x u
    exact ⟨x,V.app f x,w,u,(a.1.2 _ u).1,g,v,k _ _ u (a.1.2 _ u).1 r s⟩
  intro X z d e b m
  obtain ⟨f,a,p⟩ := m.strategy false b
  obtain ⟨y,u,r,s⟩ := h.2 f a
  obtain ⟨w,g,v⟩ := p y u
  exact ⟨N₀.app f y,y,w,(a.1.2 _ u).1,u,g,v,l _ _ (a.1.2 _ u).1 u r s⟩

def policySplit (a : actualAlphabet V δ) (d R : V.obj) (P I : a.ext.obj)
    (γ T U : V.obj) :=
  let test := localChallenge a d R P I γ
  (∀ l l', dropped V l → dropped a.ext l' →
    counterPolicies V a.ext
      (fun x y => test T (a.emb.j y) (a.emb.j (V.app l x)))
      (fun x y => test U (a.emb.j y) (a.emb.j (V.app l x)))
      (fun x y => test T y (a.ext.app l' x))
      (fun x y => test U y (a.ext.app l' x))) ∨
    counterPolicies V a.ext
      (fun x y => test U (a.emb.j x) (a.emb.j y))
      (fun x y => test T (a.emb.j x) (a.emb.j y))
      (test U) (test T)

theorem issuerRun.policy_split (r : issuerRun a' d R P' I')
    (m : moveSystem a' H κ θ d R) (p : projectionWitness (levyPresentation V δ) N γ T U)
    (n : ¬won V N) : policySplit a' d R P' I' γ T U := by
  have h := r.local_signs m p
  have e := (p.2 a'.gen).1
  rcases p.forced_side n a' with q|q
  · left
    intro l l' u v
    apply (q l l' u v).policies
    · intro x y a b _ t
      have i := (u.1.2 _ a).1
      have j := (e.negative _ _ b i).mp t
      exact ⟨(h.old _ _ b i).2.mpr j,fun w => j ((h.old _ _ b i).1.mp w)⟩
    intro x y a b t s
    have i := (v.1.2 _ a).1
    exact ⟨(h.accepted _ _ b i).mpr t,fun w => s ((h.refused _ _ b i).mp w)⟩
  right
  apply q.policies
  · intro x y a b _ t
    have j := (e.positive _ _ a b).mp t
    exact ⟨(h.old _ _ a b).1.mpr j,fun w => (h.old _ _ a b).2.mp w j⟩
  intro x y a b t s
  exact ⟨(h.refused _ _ a b).mpr t,fun w => s ((h.accepted _ _ a b).mp w)⟩

end IU13B2.Dyadic.InternalTree.Loom

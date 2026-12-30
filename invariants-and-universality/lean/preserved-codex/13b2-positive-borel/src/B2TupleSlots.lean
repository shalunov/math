import B2TuplePad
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

theorem jointInput.prefix (nw : V.mem m V.omega) (z₀ : V.Map z m κ)
    (t₁ : V.Map t₀ m κ) (u : V.sub κ U) (l : V.mem B U) (n : Nat)
    (pair : ∀ j, V.mem (s j) U ∧ V.mem (t j) U ∧ allowedAt V B i m κ z t₀ (s j) (t j)) :
    ∃ x y A, jointInput V B U i m κ z t₀ x y A ∧
      ∀ j, j < n → sharpExternalEnv V x j = s j ∧ sharpExternalEnv V y j = t j := by
  induction n generalizing s t with
  | zero =>
    obtain ⟨x,y,A,q⟩ := jointInput.base i nw z₀ t₁ u l
    exact ⟨x,y,A,q,fun _ v => (Nat.not_lt_zero _ v).elim⟩
  | succ n ih =>
    obtain ⟨x,y,A,q,r⟩ := ih (s := fun j => s (j+1)) (t := fun j => t (j+1))
      (fun j => pair (j+1))
    obtain ⟨X,Y,D,c,p,v⟩ := q.prepend nw (pair 0).1 (pair 0).2.1 (pair 0).2.2
    refine ⟨X,Y,D,c,?_⟩
    intro j h
    rw [p,v]
    cases j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j => exact r j (Nat.lt_of_succ_lt_succ h)

theorem readsSet.reads (mw : V.mem m V.omega) (l : V.Map x V.omega U)
    (m₀ : V.Map A V.omega V.omega) (d₀ : V.Map D V.omega V.omega)
    (q : ∀ i, V.mem i V.omega → V.app D i = V.succ (V.app A i))
    (r : ∀ j, V.mem j m → V.app x (V.app A j) = V.app z j)
    (p : sharpAssignmentPush V x f Y) (fm : V.Map f V.omega U) :
    readsSet V D m f Y ↔ ∀ j, V.mem j m → V.mem (V.app z j) Y := by
  have a j (v : V.mem j m) : V.atPair f (V.app D j) (V.app z j) := by
    have jw := V.omega_ord.1 _ mw _ v
    have d := (m₀.2 _ jw).1
    rw [← r j v]
    exact p.2 _ _ _ d (q _ jw) (l.2 _ d).2
  refine ⟨fun h j v => h _ _ _ v (d₀.2 _ (V.omega_ord.1 _ mw _ v)).2 (a j v),?_⟩
  intro h i j v b g k
  have w := a _ b
  rw [map_at d₀ g] at w
  rw [← map_at fm k,map_at fm w]
  exact h i b


end IU13B2.Dyadic.InternalTree.Loom

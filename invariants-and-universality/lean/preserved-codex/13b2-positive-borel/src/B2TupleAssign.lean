import B2TicketChain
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

def allowedAt (V : ZFCModel.{0}) (B i m κ z t₀ x y : V.obj) :=
  (x = y ∧ (x = B ∨ V.mem x i ∨ x = κ)) ∨
  ∃ r, V.mem r m ∧ V.app z r = x ∧ V.app t₀ r = y

structure jointInput (V : ZFCModel.{0}) (B U i m κ z t₀ x y A : V.obj) : Prop where
  left : V.Map x V.omega U
  right : V.Map y V.omega U
  allowed : ∀ k, V.mem k V.omega → allowedAt V B i m κ z t₀ (V.app x k) (V.app y k)
  index : V.Map A V.omega V.omega
  first : ∀ r, V.mem r m → V.app x (V.app A r) = V.app z r
  second : ∀ r, V.mem r m → V.app y (V.app A r) = V.app t₀ r

theorem fill_partial (z₀ : V.Map z m κ) (t : V.sub κ U) (l : V.mem B U) :
    ∃ x, V.Map x V.omega U ∧ (∀ i, V.mem i m → V.mem i V.omega → V.app x i = V.app z i) ∧
    (∀ i, V.mem i V.omega → ¬V.mem i m → V.app x i = B) := by
  obtain ⟨x,r⟩ := V.relate V.omega U (push m (push z (V.env B)))
    (fun s => (V.mem (s 0) (s 2) ∧ V.atPair (s 3) (s 0) (s 1)) ∨
      (¬ V.mem (s 0) (s 2) ∧ s 1 = s 4)) (by int16410)
  change V.Rel V.omega U x (fun j b => V.mem j m ∧ V.atPair z j b ∨ ¬V.mem j m ∧ b = B) at r
  obtain ⟨u,h⟩ := r.map (by
    intro j _
    by_cases q : V.mem j m
    · exact ⟨_,t _ (z₀.2 _ q).1,.inl ⟨q,(z₀.2 _ q).2⟩,fun _ _ k =>
        k.elim (fun w => (map_at z₀ w.2).symm) (fun w => (w.1 q).elim)⟩
    exact ⟨_,l,.inr ⟨q,rfl⟩,fun _ _ k => k.elim (fun w => (q w.1).elim) And.right⟩)
  exact ⟨x,u,fun j q w => (h j w).elim (fun t => (map_at z₀ t.2).symm)
    (fun t => (t.1 q).elim),fun j w q => (h j w).elim (fun t => (q t.1).elim) And.right⟩

theorem jointInput.base (i : V.obj) (nw : V.mem m V.omega) (z₀ : V.Map z m κ)
    (t₁ : V.Map t₀ m κ) (t : V.sub κ U) (l : V.mem B U) :
    ∃ x y A, jointInput V B U i m κ z t₀ x y A := by
  obtain ⟨x,u,r,s⟩ := fill_partial z₀ t l
  obtain ⟨y,v,r',s'⟩ := fill_partial t₁ t l
  obtain ⟨A,g⟩ := V.relate V.omega V.omega (V.env B) (fun s => s 1 = s 0) (by sets16410)
  obtain ⟨a,h⟩ := g.map (fun k w => ⟨k,w,rfl,fun _ _ e => e⟩)
  change ∀ k, V.mem k V.omega → V.app A k = k at h
  refine ⟨x,y,A,u,v,?_,a,?_,?_⟩
  · intro k w
    by_cases d : V.mem k m
    · exact .inr ⟨k,d,(r k d w).symm,(r' k d w).symm⟩
    exact .inl ⟨(s _ w d).trans (s' _ w d).symm,.inl (s _ w d)⟩
  · intro k d
    have w := V.omega_ord.1 _ nw _ d
    rw [h _ w,r _ d w]
  intro k d
  have w := V.omega_ord.1 _ nw _ d
  rw [h _ w,r' _ d w]


end IU13B2.Dyadic.InternalTree.Loom

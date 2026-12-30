import B2GroundWalk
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

structure testFamily (M : Presentation O) (p Y b H : V.obj) : Prop where
  valid : ∀ q, V.mem q H → O.valid q
  start : V.mem p H
  directed : ∀ q r, V.mem q H → V.mem r H →
    ∃ z, V.mem z H ∧ IU11121.Forcing.Refines O z q ∧ IU11121.Forcing.Refines O z r
  meets : ∀ D, V.mem D Y → ∃ q, V.mem q H ∧ V.mem q D
  pins : ∀ i, V.mem i V.omega → ∃ q u, V.mem q H ∧ fixesPrefix M b q i u

theorem coneWalk.tail (l : coneWalk M p Y b f) (z : V.mem i j)
    (t : V.mem j V.omega) : IU11121.Forcing.Refines O (V.app f j) (V.app f i) := by
  have all : ∀ n, V.mem n V.omega → ∀ k a c, V.mem k n → V.atPair f k a →
      V.atPair f n c → V.atPair M.edges c a := by
    refine V.induct (push f (V.env M.edges))
      (fun s => ∀ k a c, V.mem k (s 0) → V.atPair (s 1) k a → V.atPair (s 1) (s 0) c →
        V.atPair (s 2) c a) (by int16410) (fun _ _ _ e => (V.laws.empty_spec _ e).elim) ?_
    intro n u ih k a c g₀ e h
    rw [← map_at l.rows h]
    apply (M.edge _ _).mpr
    rcases (V.mem_succ _ _).mp g₀ with s₁|rfl
    · exact (l.desc n u).trans ((M.edge _ _).mp (ih _ _ _ s₁ e (l.rows.2 _ u).2))
    rw [← map_at l.rows e]
    exact l.desc _ u
  exact (M.edge _ _).mp (all _ t _ _ _ z (l.rows.2 _ (V.omega_ord.1 _ t _ z)).2
    (l.rows.2 _ t).2)

theorem coneWalk.family (l : coneWalk M p Y b f) : ∃ H, testFamily M p Y b H := by
  obtain ⟨H,t⟩ := V.cut M.carrier (push f (V.env V.omega))
    (fun s => ∃ i, V.mem i (s 2) ∧ V.atPair (s 1) i (s 0)) (by int16410)
  change ∀ q, V.mem q H ↔ V.mem q M.carrier ∧ ∃ i, V.mem i V.omega ∧ V.atPair f i q at t
  have hit (n) (u : V.mem n V.omega) : V.mem (V.app f n) H :=
    (t _).mpr ⟨(l.rows.2 n u).1,n,u,(l.rows.2 n u).2⟩
  have valid (a) (u : V.mem a H) := (M.valid a).mp ((t a).mp u).1
  have refl (n) (u : V.mem n V.omega) : IU11121.Forcing.Refines O (V.app f n) (V.app f n) :=
    let v := valid _ (hit n u)
    ⟨v,v,O.refl _ v⟩
  refine ⟨H,valid,l.start ▸ hit _ V.laws.infinity.1.1,?_,?_,?_⟩
  · intro q r e h
    obtain ⟨_,i,s₁,w⟩ := (t _).mp e
    obtain ⟨_,j,s₂,v⟩ := (t _).mp h
    rw [← map_at l.rows w,← map_at l.rows v]
    rcases V.omega_ord.2.2 _ _ s₁ s₂ with rfl|k|k
    · exact ⟨_,hit _ s₁,refl _ s₁,refl _ s₁⟩
    · exact ⟨_,hit _ s₂,l.tail k s₂,refl _ s₂⟩
    exact ⟨_,hit _ s₁,refl _ s₁,l.tail k s₁⟩
  · intro D d
    obtain ⟨_,r,s₁⟩ := l.meets _ d
    exact ⟨_,hit _ r,s₁⟩
  intro i c
  obtain ⟨_,a⟩ := l.pins i c
  exact ⟨_,_,hit _ (V.laws.infinity.1.2 _ c),a⟩

end IU13B2.Dyadic.InternalTree.Loom

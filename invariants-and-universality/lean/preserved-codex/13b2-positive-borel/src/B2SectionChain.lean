import B2AxisAssembly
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

def strictLink (V : ZFCModel.{0}) (γ T a b : V.obj) :=
  ∃ i j, wordAt V γ T i a ∧ wordAt V γ T j b ∧ V.mem i j ∧ V.sub a b

theorem strictLink.earlier (fm : V.Map f V.omega A)
    (step : ∀ i, V.mem i V.omega → strictLink V γ T (V.app f i) (V.app f (V.succ i)))
    (e : V.mem i j) (h : V.mem j V.omega) : V.sub (V.app f i) (V.app f j) := by
  have all : ∀ n, V.mem n V.omega → ∀ k a b, V.mem k n → V.atPair f k a →
      V.atPair f n b → V.sub a b := by
    refine V.induct (V.env f)
      (fun s => ∀ k a b, V.mem k (s 0) → V.atPair (s 1) k a → V.atPair (s 1) (s 0) b →
        V.sub a b) (by int16410) (fun _ _ _ t => (V.laws.empty_spec _ t).elim) ?_
    intro n t ih k a b l u v
    obtain ⟨_,_,_,_,_,z⟩ := step _ t
    rw [← map_at fm u,← map_at fm v]
    rcases (V.mem_succ _ _).mp l with s|rfl
    · exact fun x y => z _ (ih _ _ _ s (fm.2 _ (V.omega_ord.1 _ t _ s)).2 (fm.2 _ t).2 x y)
    exact z
  exact all _ h _ _ _ e (fm.2 _ (V.omega_ord.1 _ h _ e)).2 (fm.2 _ h).2

theorem strictLink.length (fm : V.Map f V.omega A)
    (step : ∀ i, V.mem i V.omega → strictLink V γ T (V.app f i) (V.app f (V.succ i)))
    (h : V.mem i V.omega) (d : V.Map (V.app f i) n γ) : V.sub i n := by
  have all : ∀ j, V.mem j V.omega → ∀ k a, V.mem k j → V.atPair f j a →
      ∃ u, V.atPair a k u := by
    refine V.induct (V.env f)
      (fun s => ∀ k a, V.mem k (s 0) → V.atPair (s 1) (s 0) a → ∃ u, V.atPair a k u)
      (by int16410) (fun _ _ t => (V.laws.empty_spec _ t).elim) ?_
    intro j t ih k a l u
    obtain ⟨m,o,⟨_,_,c⟩,⟨z,_,g⟩,mo,_⟩ := step _ t
    have jm : V.sub j m := by
      intro x y
      obtain ⟨_,v⟩ := ih x _ y (fm.2 _ t).2
      exact (pair_domain c v).1
    have jo : V.mem j o := (ord_compare (ord_mem V.omega_ord t)
      (ord_mem V.omega_ord z)).resolve_left fun v => not_self (jm _ (v _ mo))
    rw [← map_at fm u]
    have ko : V.mem k o := ((V.mem_succ _ _).mp l).elim
      (fun x => V.omega_ord.2.1 _ z _ jo _ x) (fun x => x.symm ▸ jo)
    exact ⟨_,(g.2 _ ko).2⟩
  intro x y
  obtain ⟨_,e⟩ := all _ h _ _ y (fm.2 _ h).2
  exact (pair_domain d e).1

end IU13B2.Dyadic.InternalTree.Loom

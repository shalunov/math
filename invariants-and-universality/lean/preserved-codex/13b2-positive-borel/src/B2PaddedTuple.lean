import B2RegionGames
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

def earlyRow (V : ZFCModel.{0}) (B i U e : V.obj) :=
  V.Map e V.omega U ∧ ∀ k, V.mem k V.omega → V.app e k = B ∨ V.mem (V.app e k) i

def paddedTuple (V : ZFCModel.{0}) (U m κ e z a : V.obj) :=
  V.Map a V.omega U ∧ V.app a m = κ ∧
  (∀ k, V.mem k m → V.app a k = V.app z k) ∧
  ∀ k, V.mem k V.omega → ¬V.mem k (V.succ m) → V.app a k = V.app e k

theorem silverFrame.pad (h : silverFrame V B 𝒥₀ i κ χ j U O₀ C₀ E₀ S₀)
    (mw : V.mem m V.omega) (a : risingTuple V m χ z) (p : earlyRow V B i U e) :
    ∃ r, paddedTuple V U m κ e z r := by
  obtain ⟨v,l,t⟩ := h.extend mw a
  obtain ⟨D,d⟩ := V.relate V.omega U (push v (push e (V.env (V.succ m))))
    (fun s => V.atPair (s 2) (s 0) (s 1) ∨
      (¬V.mem (s 0) (s 4) ∧ V.atPair (s 3) (s 0) (s 1))) (by sets16410)
  change V.Rel V.omega U D (fun k y => V.atPair v k y ∨
    (¬V.mem k (V.succ m) ∧ V.atPair e k y)) at d
  obtain ⟨r,g₀,k⟩ := select d (by
    intro n u
    by_cases b' : V.mem n (V.succ m)
    · exact ⟨_,(t.1.2 _ b').1,.inl (t.1.2 _ b').2⟩
    exact ⟨_,(p.1.2 _ u).1,.inr ⟨b',(p.1.2 _ u).2⟩⟩)
  have q n (w : V.mem n (V.succ m)) : V.app r n = V.app v n :=
    (k n (V.omega_ord.1 _ (V.laws.infinity.1.2 _ mw) _ w)).elim
      (fun s => (map_at t.1 s).symm) (fun b' => (b'.1 w).elim)
  refine ⟨r,g₀,(q _ ((V.mem_succ _ _).mpr (.inr rfl))).trans l.1,
    fun _ u => (q _ ((V.mem_succ _ _).mpr (.inl u))).trans (l.2 _ u),?_⟩
  intro n u c
  exact (k n u).elim (fun s => (c (pair_domain t.1 s).1).elim)
    (fun r₁ => (map_at p.1 r₁.2).symm)


end IU13B2.Dyadic.InternalTree.Loom

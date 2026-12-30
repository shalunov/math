import B2SeriesObstruction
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

variable {a' : actualAlphabet V δ}

variable {P' I' : a'.ext.obj}

open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {O' C' S' : V.obj}

structure criticalMark (V : ZFCModel.{0}) (H β Z : V.obj) : Prop where
  mark : ∀ x, V.atPair Z V.empty x ↔ V.mem x H
  bound : ∀ x, V.atPair Z (V.succ V.empty) x ↔ x = β

theorem criticalMark.make (h : Inaccessible V δ) (v : levels V δ W)
    (s : V.sub H (V.app W δ)) (b : V.mem β δ) :
    ∃ Z, V.sub Z (V.app W δ) ∧ criticalMark V H β Z := by
  obtain ⟨Z,z⟩ := V.cut (V.app W δ)
    (push V.empty (push (V.succ V.empty) (push H (V.env β))))
    (fun s => (∃ y, V.mem y (s 3) ∧ s 0 = V.ordered (s 1) y) ∨ s 0 = V.ordered (s 2) (s 4))
    (by sets16410)
  change ∀ x, V.mem x Z ↔ V.mem x (V.app W δ) ∧
    ((∃ y, V.mem y H ∧ x = V.ordered V.empty y) ∨ x = V.ordered (V.succ V.empty) β) at z
  have ord := v.ordinals h.1.1 (at_top _ _)
  have base := h.1.1.1 _ h.2.1 _ V.laws.infinity.1.1
  have step := inaccessible_no_last_rank h
  have prod {x y} := @rank_limit_closed_ordered V δ W x y v h.1.1 step
  have ne : V.empty ≠ V.succ V.empty := by
    intro r
    have m : V.mem V.empty (V.succ V.empty) := at_top _ _
    rw [← r] at m
    exact V.laws.empty_spec _ m
  refine ⟨Z,fun _ l => ((z _).mp l).1,?_,?_⟩
  · intro x
    constructor
    · intro l
      rcases ((z _).mp l).2 with ⟨y,q,e⟩|e
      · exact (ordered_inj (M := V) e).2.symm ▸ q
      exact (ne (ordered_inj (M := V) e).1).elim
    intro q
    exact (z _).mpr ⟨prod (ord _ base) (s _ q),.inl ⟨_,q,rfl⟩⟩
  intro x
  constructor
  · intro l
    rcases ((z _).mp l).2 with ⟨_,_,e⟩|e
    · exact (ne (ordered_inj (M := V) e).1.symm).elim
    exact (ordered_inj (M := V) e).2
  rintro rfl
  exact (z _).mpr ⟨prod (ord _ (step _ base)) (ord _ b),.inr rfl⟩


end IU13B2.Dyadic.InternalTree.Loom

import B2MovingObstruction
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

variable {C D' s' r' b' z' h' l' k' : V.obj}

variable {Q'' J' L' Y' M' : a'.ext.obj}

variable {A' B' U' n' : a'.ext.obj}

theorem finiteChallenge.overlap (c : finiteChallenge V γ T R F P I d K H L)
    (l : V.Map I V.omega V.omega)
    (s : wordAt V γ T V.empty x) (t : wordAt V γ T (V.succ V.empty) y) (h : V.sub x y)
    (v : V.mem i V.omega) :
    ∃ e, V.mem e V.omega ∧
      V.atPair R (V.app P (V.succ i)) (V.app F e) ∧
      V.atPair R (V.app P (V.succ (V.succ i))) (V.app F e) := by
  have z := V.laws.infinity.1.1
  have w := V.laws.infinity.1.2 _ v
  obtain ⟨a,g',p⟩ := c.initial _ s
  obtain ⟨b,_,o,r⟩ := c.shrink _ _ _ _ s z g' p
  obtain ⟨j,q,m⟩ := choice_prefix_bound l w
  obtain ⟨e,ew,k,d',_,u⟩ := c.extendMove _ _ _ _ _ s t h z o r _ q
  have old (i) (b : V.mem i V.omega) : V.empty = i ∨ V.mem V.empty i := by
    rcases V.omega_ord.2.2 _ _ z b with a|a|a
    · exact .inl a
    · exact .inr a
    exact (V.laws.empty_spec _ a).elim
  have earlier (n) (a : n = V.succ i ∨ V.mem n (V.succ i)) :=
    d' _ (V.omega_ord.2.1 _ ew _ k _ (m n a))
  exact ⟨e,ew,u _ v (old _ v) (earlier _ (.inr (at_top _ _))),
    u _ w (old _ w) (earlier _ (.inl rfl))⟩

theorem movingLetter.critical {m : localMove V δ W H κ ℓ θ R Y j A}
    {l k r y' j' B : V.obj} {m' : localMove V δ W H k l θ r y' j' B}
    (e : movingLetter V ℓ u m.issue.record = movingLetter V l v m'.issue.record) : κ = k :=
  (ordered_inj (M := V) (ordered_inj (M := V)
    (ordered_inj (M := V) (ordered_inj (M := V) e).2).2).2).1


end IU13B2.Dyadic.InternalTree.Loom

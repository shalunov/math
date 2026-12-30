import B2SectionHeight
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

def leastHeight (V : ZFCModel.{0}) (ω γ T x y w α : V.obj) :=
  admitsHeight V ω γ T x y w α ∧ ∀ β, V.mem β α → ¬admitsHeight V ω γ T x y w β

theorem heightOrdFO (a : Nat) : Uniform (fun M s => M.Ordinal (s a)) := by
  unfold Sets.Ordinal Sets.isTrans
  packetFO

theorem linkedAt.formula (ω γ T x y w v : Nat) :
    Uniform (fun M s => linkedAt M (s ω) (s γ) (s T) (s x) (s y) (s w) (s v)) := by
  unfold linkedAt
  repeat first | apply graph_mapF | apply sectionFO | apply subF | apply memF | apply con | apply exF

theorem admitsHeight.formula (ω γ T x y w α : Nat) :
    Uniform (fun M s => admitsHeight M (s ω) (s γ) (s T) (s x) (s y) (s w) (s α)) := by
  unfold admitsHeight
  repeat first | apply heightOrdFO | apply graph_mapF | apply linkedAt.formula |
    apply SyntaxAll.entryF | apply memF | apply con | apply toF | apply exF | apply allF

theorem leastHeight.formula (ω γ T x y w α : Nat) :
    Uniform (fun M s => leastHeight M (s ω) (s γ) (s T) (s x) (s y) (s w) (s α)) := by
  unfold leastHeight
  repeat first | apply admitsHeight.formula | apply memF | apply con | apply notF | apply toF | apply allF

theorem leastHeight.obtain (h : admitsHeight V ω γ T x y w α) :
    ∃ β, leastHeight V ω γ T x y w β := by
  obtain ⟨φ,u⟩ := admitsHeight.formula 1 2 3 4 5 6 0
  obtain ⟨Y,s₁⟩ := V.cut (V.succ α) (push ω (push γ (push T (push x (push y (V.env w))))))
    (fun s => admitsHeight V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0)) ⟨φ,u V⟩
  change ∀ b, V.mem b Y ↔ V.mem b (V.succ α) ∧ admitsHeight V ω γ T x y w b at s₁
  obtain ⟨b,m,k⟩ := V.laws.foundation _ (nonempty_set ((s₁ α).mpr
    ⟨(V.mem_succ _ _).mpr (.inr rfl),h⟩))
  obtain ⟨z,t⟩ := (s₁ b).mp m
  refine ⟨b,t,fun c r q => k _ r ((s₁ _).mpr ⟨(V.mem_succ _ _).mpr (.inl ?_),q⟩)⟩
  exact ((V.mem_succ _ _).mp z).elim (fun v => h.ord.1 _ v _ r) (fun v => v ▸ r)

theorem leastHeight.drop (h : leastHeight V ω γ T x y w α)
    (l : linkedAt V ω γ T x y w v) (k : leastHeight V ω γ T x y v β) : V.mem β α := by
  obtain ⟨c,s₁,t⟩ := h.1.drop l
  exact (ord_compare k.1.ord h.1.ord).resolve_left (fun r => k.2 _ (r _ s₁) t)

theorem leastHeight.unique (h : leastHeight V ω γ T x y w α)
    (k : leastHeight V ω γ T x y w β) : α = β := by
  have u := (ord_compare h.1.ord k.1.ord).resolve_right (fun s₁ => k.2 _ s₁ h.1)
  have v := (ord_compare k.1.ord h.1.ord).resolve_right (fun s₁ => h.2 _ s₁ k.1)
  exact V.laws.ext _ _ (fun a => ⟨v _,u _⟩)

end IU13B2.Dyadic.InternalTree.Loom

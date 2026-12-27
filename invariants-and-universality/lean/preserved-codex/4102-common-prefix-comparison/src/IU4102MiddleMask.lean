import IU4102IncidentBits
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}

def TargetMask (w D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ n S : V) : Prop :=
  ∀ b, b ∈ S ↔ b ∈ w ∧ MiddleBit D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ n b

def targetMaskF (w D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ n S : Nat) : F :=
  .all (iffF (.mem 0 (S+1)) (both (.mem 0 (w+1))
    (middleBitF (D₀+1) (D₁+1) (D₂+1) (i+1) (c₀+1) (c₁+1) (c₃+1) (c₄+1) (p₀+1) (p₁+1) (p₂+1) (p₃+1) (q₀+1) (q₁+1) (q₂+1) (q₃+1) (n+1) 0)))

theorem targetMaskS (s : Nat → V) (w D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ n S : Nat) :
    sat (targetMaskF w D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ n S) s ↔
      TargetMask (s w) (s D₀) (s D₁) (s D₂) (s i) (s c₀) (s c₁) (s c₃) (s c₄) (s p₀) (s p₁) (s p₂) (s p₃) (s q₀) (s q₁) (s q₂) (s q₃) (s n) (s S) := by
  simp only [targetMaskF,TargetMask,sat,iffS,andS,middleBitS,push]

theorem middleMask (H : ZF V) (w D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : V) :
    ∃ S, graph S (el w) (fun v => sub v w) ∧
      ∀ n v, val S n v → TargetMask w D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ n v := by
  obtain ⟨S,gS,e⟩ := codedGraph (A := el w) (T := fun v => sub v w) H ⟨w,fun _ => Iff.rfl⟩
    (TargetMask w D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃) (targetMaskF 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 1 0)
    (push w (push D₀ (push D₁ (push D₂ (push i (push c₀ (push c₁ (push c₃ (push c₄ (push p₀ (push p₁ (push p₂ (push p₃ (push q₀ (push q₁ (push q₂ (fun _ => q₃)))))))))))))))))
    (by intros; simp only [targetMaskS,push]) (by
      intro n _
      obtain ⟨U,read⟩ := sep H w (MiddleBit D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ n)
        (middleBitF 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 0)
        (push D₀ (push D₁ (push D₂ (push i (push c₀ (push c₁ (push c₃ (push c₄ (push p₀ (push p₁ (push p₂ (push p₃ (push q₀ (push q₁ (push q₂ (push q₃ (fun _ => n)))))))))))))))))
        (by intro; simp only [middleBitS,push])
      exact ⟨U,fun b bu => ((read b).mp bu).1,fun v =>
        ⟨fun test => ext H fun b => (test b).trans (read b).symm,fun eq => eq.symm ▸ read⟩⟩)
  exact ⟨S,gS,fun n v nv => ((e n v).mp nv).2⟩

def HasMiddleBits (w D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D : V) : Prop :=
  ∀ n b, n ∈ w → b ∈ w → (LinkBit D i n b ↔ MiddleBit D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ n b)

theorem HasMiddleBits.left (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (bits : HasMiddleBits w D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D) (nw : n ∈ w) (inc : Incident c₀ b) :
    LinkBit D i n b ↔ WingBit D₀ D₂ i c₃ c₀ p₂ p₀ q₂ q₀ n b := by
  obtain ⟨r,rb⟩ := id inc
  have neg := pat.parts.between.excludes inc
  refine (bits n b nw (typed pat.parts.left.labels rb).2).trans ⟨?_,Or.inl⟩
  rintro (y|y|y)
  · exact y
  · exact (neg y.incident).elim
  exact (y.1 inc).elim

theorem HasMiddleBits.right (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (bits : HasMiddleBits w D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D) (nw : n ∈ w) (inc : Incident c₁ b) :
    LinkBit D i n b ↔ WingBit D₁ D₂ i c₄ c₁ p₃ p₁ q₃ q₁ n b := by
  obtain ⟨r,rb⟩ := id inc
  have neg := pat.parts.between.reverse.excludes inc
  refine (bits n b nw (typed pat.parts.right.labels rb).2).trans ⟨?_,fun y => .inr (.inl y)⟩
  rintro (y|y|y)
  · exact (neg y.incident).elim
  · exact y
  exact (y.2.1 inc).elim

theorem HasMiddleBits.onReserve (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (bits : HasMiddleBits w D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D) (nw : n ∈ w) (inc : Incident c₂ b) :
    LinkBit D i n b ↔ LinkBit D₂ i n b := by
  obtain ⟨r,rb⟩ := id inc
  have neg₀ := pat.parts.away₀.reverse.excludes inc
  have neg₁ := pat.parts.away₁.reverse.excludes inc
  refine (bits n b nw (typed pat.parts.reserve.labels rb).2).trans
    ⟨?_,fun y => .inr (.inr ⟨neg₀,neg₁,y⟩)⟩
  rintro (y|y|y)
  · exact (neg₀ y.incident).elim
  · exact (neg₁ y.incident).elim
  exact y.2.2


end IU4102.Native

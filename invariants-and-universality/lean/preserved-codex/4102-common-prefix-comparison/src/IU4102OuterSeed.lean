import IU4102MiddleRealization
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

structure OuterSeed (X B E k i j c₃ c₄ p₂ p₃ q₂ q₃ e₂ e₃ D₀ D₁ D₂ : V) : Prop where
  in₀ : D₀ ∈ X
  in₁ : D₁ ∈ X
  in₂ : D₂ ∈ X
  pre₀ : RawBelow D₀ D₂ k
  pre₁ : RawBelow D₁ D₂ k
  bits₀ : ClassBits D₀ i c₃ p₂
  bits₁ : ClassBits D₁ i c₄ p₃
  extra₀ : ExtraBits D₀ j p₂ q₂ e₂
  extra₁ : ExtraBits D₁ j p₃ q₃ e₃
  initial : ∃ J, val B D₂ J ∧ SimplePrefix E J k

theorem DualPattern.extendOuter (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (ka : k ∈ a) (ki : succ k i)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (ends : OuterSeed X B E k i j c₃ c₄ p₂ p₃ q₂ q₃ e₂ e₃ D₀ D₁ D₂) :
    ∃ D, MiddleRealization w a k c₂ D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D ∧
      TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D := by
  obtain ⟨D,real⟩ := pat.realizeMiddle H ka ki
    ((data.raw _).mp ends.in₀) ((data.raw _).mp ends.in₁) ((data.raw _).mp ends.in₂)
  have dx := (data.raw D).mpr real.raw
  obtain ⟨J,dj⟩ := total data.family dx
  obtain ⟨J₂,dj₂,s⟩ := ends.initial
  have old : ReadDiagrams w a L W P A G K M C E Q X B D₂ D J₂ J :=
    ⟨data.toFixedBank,hw,ha,lad,tw,dj₂,dj⟩
  refine ⟨D,real,ends.in₀,ends.in₁,dx,
    ⟨ends.pre₀.trans real.before,real.left,ends.bits₀,?_,?_,ends.extra₀,?_⟩,
    ⟨ends.pre₁.trans real.before,real.right,ends.bits₁,?_,?_,ends.extra₁,?_⟩,
    J,dj,fun m mk f mf => s m mk f ((old.commonRead H ka real.before m mk f).mpr mf)⟩
  · intro m n b group sh
    by_cases ia : i ∈ a
    · obtain ⟨s,sb,_⟩ := sh
      have inc : Incident c₀ b := ⟨s,sb⟩
      have w' := InGroup.types pat.mid₀.classes m n group
      obtain ⟨d,md,nd⟩ := id group
      have gp := pat.mid₀.classes.labels
      exact ((real.bits ia).left pat w'.1 inc).trans
        (Iff.trans ⟨WingBit.copy gp group,WingBit.copy gp ⟨d,nd,md⟩⟩
          ((real.bits ia).left pat w'.2 inc).symm)
    exact iff_of_false (noBits real.raw ia m b) (noBits real.raw ia n b)
  · intro m n r b mn sh
    by_cases ia : i ∈ a
    · obtain ⟨s,_,sb⟩ := id sh
      have nw := (MemberPair.types pat.out₀.classes pat.mid₀.classes mn).2
      exact (WingBit.cross pat.out₀ pat.mid₀ ends.bits₀ mn sh).trans
        ((real.bits ia).left pat nw ⟨s,sb⟩).symm
    exact iff_of_false (noBits ((data.raw _).mp ends.in₀) ia m r) (noBits real.raw ia n b)
  · rintro m n b ⟨d,md,nd⟩ _
    have eq := pat.mid₀.extra.unique (fun h' => h'.1 trivial) m n d md nd
    subst n
    exact Iff.rfl
  · intro m n b group sh
    by_cases ia : i ∈ a
    · obtain ⟨s,sb,_⟩ := sh
      have inc : Incident c₁ b := ⟨s,sb⟩
      have w' := InGroup.types pat.mid₁.classes m n group
      obtain ⟨d,md,nd⟩ := id group
      have gp := pat.mid₁.classes.labels
      exact ((real.bits ia).right pat w'.1 inc).trans
        (Iff.trans ⟨WingBit.copy gp group,WingBit.copy gp ⟨d,nd,md⟩⟩
          ((real.bits ia).right pat w'.2 inc).symm)
    exact iff_of_false (noBits real.raw ia m b) (noBits real.raw ia n b)
  · intro m n r b mn sh
    by_cases ia : i ∈ a
    · obtain ⟨s,_,sb⟩ := id sh
      have nw := (MemberPair.types pat.out₁.classes pat.mid₁.classes mn).2
      exact (WingBit.cross pat.out₁ pat.mid₁ ends.bits₁ mn sh).trans
        ((real.bits ia).right pat nw ⟨s,sb⟩).symm
    exact iff_of_false (noBits ((data.raw _).mp ends.in₁) ia m r) (noBits real.raw ia n b)
  · rintro m n b ⟨d,md,nd⟩ _
    have eq := pat.mid₁.extra.unique (fun h' => h'.1 trivial) m n d md nd
    subst n
    exact Iff.rfl


end IU4102.Native

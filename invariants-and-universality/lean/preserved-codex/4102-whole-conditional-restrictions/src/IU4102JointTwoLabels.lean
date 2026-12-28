import IU4102JointWireLift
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
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}

variable {P' : V}

theorem WingLabels.pairedData (gh : WingLabels w c₃ c₀ f g h) (fi : inj f) (fg : ApartRows f g)
    (left : RawAddressData w a Y) (right' : RawAddressData w a Z)
    (same : SharedData Y Z k c₃ c₀) (b : V) :
    (∀ v, TripleDatum k Y Y Z h h f b v → CellShape w k v) ∧
    ∀ u v, TripleDatum k Y Y Z h h f b u → TripleDatum k Y Y Z h h f b v → u = v := by
  constructor
  · intro v dv
    rcases dv with d|d|d
    · exact d.shape left
    · exact d.shape left
    exact d.shape right'
  have one : ∀ x, TripleDatum k Y Y Z h h f b x →
      SlotDatum Y k h b x ∨ SlotDatum Z k f b x := by
    rintro x (d|d|d)
    exact .inl d
    exact .inl d
    exact .inr d
  intro x y dx dy
  rcases one x dx with l|r'
  · rcases one y dy with m|n
    · exact l.single left gh.inject m
    exact l.together right' gh fi fg same n
  rcases one y dy with m|n
  · exact (m.together right' gh fi fg same r').symm
  exact r'.single right' fi n

theorem WingLabels.pairedStream (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (fi : inj f) (fg : ApartRows f g) (left : RawAddressData w a Y) (right' : RawAddressData w a Z)
    (same : SharedData Y Z k c₃ c₀) :
    ∃ x, maps x w w ∧ LabelRead w I z o k h Y x ∧ LabelRead w I z o k f Z x := by
  have data := gh.pairedData fi fg left right' same
  have req (l : V) (lw : l ∈ w) :
      ∃ u, u ∈ w ∧ ∀ r, StreamRequest I z o k Y Y Z h h f l r ↔ r = u := by
    obtain ⟨b,n,_,nw,key⟩ := num.decode l lw
    have col : ∃ u, u ∈ w ∧ ∀ r, ColumnRequest k Y Y Z h h f b n r ↔ r = u := by
      by_cases has : ∃ v, TripleDatum k Y Y Z h h f b v
      · obtain ⟨v,dv⟩ := has
        obtain ⟨ty,single⟩ := data b
        obtain ⟨u,uw,read⟩ := supplyDigit H hw (ty _ dv) nw
        refine ⟨u,uw,fun r => ⟨?_,fun e' => .inl ⟨v,dv,(read r).mpr e'⟩⟩⟩
        rintro (⟨v',dv',digit⟩|⟨ne,_⟩)
        · exact (read r).mp ((single v' v dv' dv) ▸ digit)
        exact (ne ⟨v,dv⟩).elim
      obtain ⟨u,uw,zu⟩ := hw.1.1
      refine ⟨u,uw,fun r => ⟨?_,fun e' => .inr ⟨has,e'.symm ▸ zu⟩⟩⟩
      rintro (⟨v,dv,_⟩|⟨_,zr⟩)
      · exact (has ⟨v,dv⟩).elim
      exact emptyEq H zr zu
    obtain ⟨u,uw,read⟩ := col
    refine ⟨u,uw,fun r => ⟨fun test => (read r).mp (test b n key),?_⟩⟩
    intro ru b' n' key'
    obtain ⟨rfl,rfl⟩ := num.unique l b n b' n' key key'
    exact (read r).mpr ru
  obtain ⟨x,gx,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (StreamRequest I z o k Y Y Z h h f) (streamRequestF 2 3 4 5 6 6 7 8 8 9 1 0)
    (push I (push z (push o (push k (push Y (push Z (push h fun _ => f)))))))
    (by intros; simp only [streamRequestS,push]) req
  have hit : ∀ b v, b ∈ w → TripleDatum k Y Y Z h h f b v →
      TrialCell w I z o x k b v := by
    intro b v bw dv
    obtain ⟨shape,single⟩ := data b
    apply suppliedCell H hw (shape v dv)
    intro n u nw
    constructor
    · rintro ⟨l,key,lu⟩
      rcases ((read l u).mp lu).2 b n key.2.1 with ⟨v',dv',sup⟩|⟨ne,_⟩
      · exact (single v' v dv' dv) ▸ sup
      exact (ne ⟨v,dv⟩).elim
    intro digit
    obtain ⟨l,lw,test⟩ := firstNumber H hw num bw nw
    have key := (test l).mpr rfl
    refine ⟨l,key,(read l u).mpr ⟨lw,?_⟩⟩
    intro b' n' key'
    obtain ⟨rfl,rfl⟩ := num.unique l b n b' n' key.2.1 key'
    exact .inl ⟨v,dv,digit⟩
  exact ⟨x,gx,fun m b _ mb mv => hit _ _ (typed gh.labels mb).2 (.inl ⟨m,mb,mv⟩),
    fun m b _ mb mv => hit _ _ (typed gf mb).2 (.inr (.inr ⟨m,mb,mv⟩))⟩

end IU4102.Native

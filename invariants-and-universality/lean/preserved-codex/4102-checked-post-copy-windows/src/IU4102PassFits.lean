import IU4102PassNear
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



/-- The signed disagreement is on Z₀,Z₁. The actual diagram moves
are on Y₂,Y₃. At every requested length these give the same finite
observations and both full incident records. -/
def Passage (w a L W I z o N k i j l p₂ p₃ e₂ e₃ p₄ p₅ D₀ D₁ D t f : V) : Prop :=
  ∀ S₀ S₁ U₀ U₁ Y₀ Y₁ r b, PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ r b →
    MarkBank w a L W S₀ → MarkBank w a L W S₁ →
    ∀ x y x' y' d, IncidentLevel a k i j l x y → IncidentLevel a k i j l x' y' → d ∈ w →
    ∃ b₀ b₁, b₀ ∈ w ∧ b₁ ∈ w ∧
    ∀ t₀ t₁ c h₀ h₁ g₀ g₁, t₀ ∈ w → t₁ ∈ w → t₀ ∉ b₀ → t₁ ∉ b₁ → c ∈ w →
      maps h₀ w w → maps h₁ w w → maps g₀ w w → maps g₁ w w →
      ∃ U₂ U₃ m₀ m₁ Y₂ Y₃ s, PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₂ U₃ Y₂ Y₃ s b ∧ maps s w w ∧ SameWord r s b ∧
        Revision w a L W k S₀ U₀ U₂ ∧ Revision w a L W k S₁ U₁ U₃ ∧
        rel U₂ x m₀ t₀ ∧ rel U₃ x' m₁ t₁ ∧ FreshAt p₂ e₂ k i x m₀ c ∧ FreshAt p₃ e₃ k i x' m₁ c ∧
        Fits a k x y t₀ d h₀ g₀ Y₂ ∧ Fits a k x' y' t₁ d h₁ g₁ Y₃ ∧
        ∀ b', b' ∈ w → ∃ z' Z₀ Z₁, maps z' w w ∧ Passes w D z' ∧
          SameWord r z' b ∧ SameWord s z' b' ∧ val p₄ z' Z₀ ∧ val p₅ z' Z₁ ∧
          Near w I z o N b' Y₂ Z₀ ∧ Near w I z o N b' Y₃ Z₁ ∧
          Fits a k x y t₀ d h₀ g₀ Z₀ ∧ Fits a k x' y' t₁ d h₁ g₁ Z₁ ∧ ¬ Observed t f Z₀ Z₁

theorem OuterWindows.passage (H : ZF V) (hw : omega w) (ad : AD w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ka : k ∈ a) (ia : i ∈ a) (ki : succ k i) (ij : succ i j) (jl : succ j l)
    (tests : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D)
    (outer : OuterWindows w a L W I z o N k i j l p₂ p₃ e₂ e₃ p₄ p₅ D₀ D₁) : Passage w a L W I z o N k i j l p₂ p₃ e₂ e₃ p₄ p₅ D₀ D₁ D t f := by
  intro S₀ S₁ U₀ U₁ Y₀ Y₁ r b old m₀ m₁ x y x' y' d ax ay dw
  obtain ⟨b₀,b₁,bw₀,bw₁,run⟩ := outer _ _ _ _ _ _ _ _ old m₀ m₁ _ _ _ _ _ ax ay dw
  refine ⟨b₀,b₁,bw₀,bw₁,?_⟩
  intro t₀ t₁ c h₀ h₁ g₀ g₁ tw₀ tw₁ tb₀ tb₁ cw gh₀ gh₁ gg₀ gg₁
  obtain ⟨U₂,U₃,n₀,n₁,Y₂,Y₃,s,new',gs,rs,rev₀,rev₁,at₀,at₁,fr₀,fr₁,fit₀,fit₁⟩ :=
    run _ _ _ _ _ _ _ tw₀ tw₁ tb₀ tb₁ cw gh₀ gh₁ gg₀ gg₁
  refine ⟨U₂,U₃,n₀,n₁,Y₂,Y₃,s,new',gs,rs,rev₀,rev₁,at₀,at₁,fr₀,fr₁,fit₀,fit₁,?_⟩
  intro b' bw'
  obtain ⟨a₀,aw₀,bound₀⟩ := incidentBound H hw num bank x y t₀ dw
  obtain ⟨a₁,aw₁,bound₁⟩ := incidentBound H hw num bank x' y' t₁ dw
  obtain ⟨h,hw',lh,rh⟩ := jointLength H hw aw₀ aw₁
  obtain ⟨e',ew,be,be'⟩ := jointLength H hw old.length bw'
  obtain ⟨q,qw,hq,eq⟩ := jointLength H hw hw' ew
  obtain ⟨z',gz,sz,pass⟩ := passInWord H hw ad tests gs qw
  obtain ⟨Z₀,v₀⟩ := total pair'.graphs.1 gz
  obtain ⟨Z₁,v₁⟩ := total pair'.graphs.2 gz
  have near := pair'.nearPair H hw num bank chart new'.code₀ new'.code₁ v₀ v₁ qw sz
  have raw₀ := (chart.space _).mp (typed pair'.graphs.1 v₀).2
  have raw₁ := (chart.space _).mp (typed pair'.graphs.2 v₁).2
  have left := ax.types ki ij jl ka ia
  have right' := ay.types ki ij jl ka ia
  have sub' : sub b' q := fun n nb => eq n (be' n nb)
  exact ⟨z',Z₀,Z₁,gz,pass,rs.trans (sz.cut (fun n nb => eq n (be n nb))),sz.cut sub',v₀,v₁,
    fun j' i' m n r' t' jb => near.1 j' i' m n r' t' (sub' _ jb),
    fun j' i' m n r' t' jb => near.2 j' i' m n r' t' (sub' _ jb),
    near.1.copyFits H hw num bank new'.move₀.target raw₀ fit₀
      (fun n j' nd p' => hq _ (lh _ (bound₀ n j' nd p'))) left.1 left.2.1 tw₀ dw left.2.2,
    near.2.copyFits H hw num bank new'.move₁.target raw₁ fit₁
      (fun n j' nd p' => hq _ (rh _ (bound₁ n j' nd p'))) right'.1 right'.2.1 tw₁ dw right'.2.2,
    fun hit => miss z' gz pass ⟨Z₀,Z₁,v₀,v₁,hit⟩⟩

end IU4102.Native

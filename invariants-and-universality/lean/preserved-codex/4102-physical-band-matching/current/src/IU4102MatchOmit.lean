import IU4102MatchAvoid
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

theorem OpenTypedChart.avoid (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (zk : void k) (ki : succ k i) (ij : succ i j) (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂) (x : V) :
    ∃ D, RealTests w D ∧ ∀ r, Passes w D r → ∀ t, t ∈ w → AvoidsSlot w V₀ k t x r := by
  obtain ⟨D,gD,read⟩ := codedGraph (A := el w)
    (T := fun U => (∀ r, r ∈ U → maps r w w) ∧ RealOpen w U ∧ RealDense w U) H
    ⟨w,fun _ => Iff.rfl⟩ (fun t A => ∀ r, r ∈ A ↔ maps r w w ∧ AvoidsSlot w V₀ k t x r)
    (.all (iffF (.mem 0 1) (both (mapsF 0 3 3)
      (ex (ex (both (valF 6 2 1) (both (relF 1 7 4 0)
        (ex (both (.mem 0 6) (.imp (iffF (columnZeroF 8 1 0) (columnZeroF 8 9 0)) .bot))))))))))
    (push w (push V₀ (push k fun _ => x)))
    (by intros; simp only [AvoidsSlot,DiffersAt,exS,andS,valS,relS,sat,iffS,columnZeroS,mapsS,Not,push])
    (by
      intro t tw
      obtain ⟨A,eq⟩ := avoidSet H w V₀ k t x
      exact ⟨A,⟨fun r ra => ((eq r).mp ra).1,
        full.slot H hw num bank chart ka zk ki ij wing mid tw eq⟩,
        fun B => ⟨fun h => ext H fun r => (h r).trans (eq r).symm,fun e => e.symm ▸ eq⟩⟩)
  refine ⟨D,gD,?_⟩
  intro r pass t tw
  obtain ⟨A,ta,ra⟩ := pass t tw
  exact ((((read t A).mp ta).2 r).mp ra).2

/-- The order of test and triple selection is essential. This excludes all
reindexings, with no restriction to marked or jointly named permutations. -/
theorem OpenTypedChart.afterFreeze (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (zk : void k) (ki : succ k i) (ij : succ i j) (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (raw : RawAddressData w a D₀) :
    ∃ D, RealTests w D ∧ ∀ D₂, ¬ MeetsByIndex w a L W V₀ V₁ D D₀ D₂ := by
  obtain ⟨m,mw,_⟩ := hw.1.1
  obtain ⟨x,mx⟩ := raw.cellAt ka mw
  obtain ⟨D,tests,no⟩ := full.avoid H hw num bank chart ka zk ki ij wing mid x
  refine ⟨D,tests,?_⟩
  rintro D₂ ⟨r,Y,Z,_,pass,ry,_,⟨U,mv⟩,_⟩
  obtain ⟨t,mt⟩ := mv.per.defined ka mw
  obtain ⟨Y',y,ry',ty',n,_,ne⟩ := no r pass t (mv.per.types mt).2.2
  cases unique full.graphs.1 ry ry'
  cases mv.target.cellUnique (mv.bottomFixed zk mt mx) ty'
  exact ne Iff.rfl

end IU4102.Native

import IU4102JointFullDepth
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

def RowRealization (w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D D₀ D₂ : V) : Prop :=
  ∀ S₀ S U₀ U Y₀ Y s d h, PairWindow w a L W I z o N k V₀ V₁ D₀ D₂ S₀ S U₀ U Y₀ Y s d →
    JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U → MarkBank w a L W S → h ∈ w →
    ∃ r Y' Z, maps r w w ∧ SameWord s r d ∧ Passes w D r ∧ val V₀ r Y' ∧ val V₁ r Z ∧
      ∀ b, b ∈ w → sub h b →
        ∃ B R Y₂ q, Grows w a L W S U B R ∧ JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ R ∧
          val V₀ q Y₀ ∧ val V₁ q Y₂ ∧ SameWord s q d ∧ DiagramMove w a L W R D₂ Y₂ ∧
          FullWindow k i j c₀ b h Y₂ Z

set_option maxHeartbeats 2000000 in
theorem ActionSections.realize (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (test : MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₂)
    (seed : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (away : ApartRows c₀ c₂) (trial : PartTrials w a L W k i D₂ (Incident c₂))
    (sections : ActionSections w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D D₀ D₂) :
    RowRealization w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D D₀ D₂ := by
  intro S₀ S U₀ U Y₀ Y s d h win joint marks hw'
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  obtain ⟨h₀,w₀,free₀⟩ := marks.freeAfter H trees joint.right ka
  obtain ⟨h₁,w₁,free₁⟩ := marks.freeAfter H trees joint.right ia
  obtain ⟨h₂,w₂,h₀₂,h₁₂⟩ := jointLength H hw w₀ w₁
  obtain ⟨m,mw,h₂₃,hm⟩ := jointLength H hw w₂ hw'
  obtain ⟨l,lw,bound⟩ := finiteBlock H hw num bank k i j mw
  obtain ⟨l',lw',ll,dl⟩ := jointLength H hw lw win.length
  obtain ⟨r,Y',Z,gr,sr,pass,ry,rz,_,keep⟩ := sections _ _ _ _ _ _ _ joint win.move₀ win.move₁
    win.code₀ win.code₁ lw' mw
  refine ⟨r,Y',Z,gr,sr.cut dl,pass,ry,rz,?_⟩
  intro b bw hb
  have raw := (chart.space _).mp (typed full.graphs.2 rz).2
  have near := (full.keep _ _ _ _ _ _ _ win.code₀ win.code₁ ry rz lw (sr.cut ll)).2
  obtain ⟨T,edit⟩ := chart.truncate H trees num bank ki ij ia hw' win.move₁.target raw
  obtain ⟨Q,raw',fit,upper,read⟩ := edit.restore (S := S) H trees num bank ki ij ia bw mw
    win.move₁ raw
    (fun t mt => h₂₃ _ (h₀₂ _ (Classical.byContradiction fun no => free₀ t no mt)))
    (fun t mt => h₂₃ _ (h₁₂ _ (Classical.byContradiction fun no => free₁ t no mt)))
    hm bound near keep hb c₀
  obtain ⟨A,R,Y₂,step,banks,new',rect,_⟩ :=
    fit.rectangle H trees zz tr ki ij ia mid test joint away trial marks win.move₁
      raw' bw bw upper
  have same := banks.transport H trees ka ki ij wing mid win.move₀ new' seed
  have near' := win.win₁.near H win.move₁ new' step.2.2.2
  have refl : Near w I z o N d Y₀ Y₀ := by
    intro _ _ _ _ _ _ _ _ l r
    cases win.move₀.target.cellUnique l r
    exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩
  obtain ⟨q,_,word,qy,qz⟩ := full.reopen _ _ _ _ _ _ win.code₀ win.code₁
    (typed full.graphs.1 win.code₀).2 ((chart.space _).mpr new'.target) same win.length refl near'
  exact ⟨A,R,Y₂,q,step,banks,qy,qz,word,new',read _ rect⟩


end IU4102.Native

import IU4102LockEscape
import IU4102NativeTraceRevision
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



theorem PairWindow.serviceTraceAtSplit (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (ki : succ k i) (ia : i ∈ a)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) (pre : RawBelow D₀ D₁ k)
    (tests : TraceTests w I z o i c₃ p₄ T₀) (sh : SharedLabels w a L W k c₃ True)
    (old : PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ r b) (bk₀ : MarkBank w a L W S₀) (bk₁ : MarkBank w a L W S₁)
    (tr : PartTrials w a L W k i Y₀ (fun m => ¬ Incident c₃ m)) :
    RepairsTrace w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ T₀ r b := by
  intro j₀ j₁ x₀ x₁ y₀ y₁ n ja jb xw xv yw yv nw
  obtain ⟨J₀,m₀,inc₀,way₀⟩ := bk₀.track H trees old.move₀.per ja xw yw
  obtain ⟨J₁,m₁,inc₁,way₁⟩ := bk₁.track H trees old.move₁.per jb xv yv
  obtain ⟨U₂,rev,good⟩ := m₀.traceRevisionAtSplit H trees ka ki ia sh old.move₀ tr
  have lower : Revision w a L W k S₀ U₀ U₂ :=
    ⟨rev.per,fun _ _ _ h => rev.keep _ _ _ (inc₀ _ _ h),rev.before⟩
  obtain ⟨Y₂,Y₃,s,win,gs,same⟩ := old.revise H trees num bank chart mask pair' ka
    pre lower (old.move₁.per.still k S₁)
  have pass := (tests.exactly num pair'.graphs win.code₀).mpr (good _ win.move₀)
  obtain ⟨d,bd,serve⟩ := tests.1.serve H trees.nats pass old.length nw
  obtain ⟨G₀,mb₀,a₀,v₀⟩ := m₀.recordWindow H trees num bank win.move₀ serve.1
  obtain ⟨G₁,mb₁,a₁,v₁⟩ := m₁.recordWindow H trees num bank win.move₁ serve.1
  exact ⟨G₀,G₁,U₂,Y₂,Y₃,s,d,⟨win.code₀,win.code₁,win.move₀,win.move₁,win.prefixEq,
    mb₀.1,mb₁.1,serve.1,v₀,v₁⟩,mb₀,mb₁,
    fun _ _ h => a₀ _ _ (inc₀ _ _ h),fun _ _ h => a₁ _ _ (inc₁ _ _ h),lower,
    way₀.more a₀ rev.keep,way₁.more a₁ (fun _ _ _ _ h => h),gs,same,bd,pass,serve⟩


theorem SectionClash.escapeAtSplit (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (ki : succ k i) (ia : i ∈ a)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) (pre : RawBelow D₀ D₁ k)
    (tests : TraceTests w I z o i c₃ p₄ T₀) (sh : SharedLabels w a L W k c₃ True)
    (tr : PartTrials w a L W k i D₀ (fun m => ¬ Incident c₃ m)) (clash : SectionClash w a L W I z o N k u v M r p₄ p₅ D₀ D₁ T₀ D' s) :
    OperationalClash w a L W I z o N k u v M r p₄ p₅ D₀ D₁ T₀ D' s ∧ MeetsByIndex w a L W p₄ p₅ T₀ D₀ D₁ := by
  have more : OperationalClash w a L W I z o N k u v M r p₄ p₅ D₀ D₁ T₀ D' s := by
    intro b bw
    obtain ⟨S₀,S₁,U₀,U₁,l,t,d,win,b₀,b₁,lw,gt,lock,word,bd,pass,serve,bad⟩ := clash b bw
    exact ⟨S₀,S₁,U₀,U₁,l,t,d,win,b₀,b₁,lw,gt,lock,word,bd,pass,serve,bad,
      win.serviceTraceAtSplit H trees num bank chart pair' ka ki ia mask pre tests sh b₀ b₁ tr⟩
  obtain ⟨z,zw,_⟩ := trees.nats.1.1
  obtain ⟨_,_,_,_,l,_,_,_,_,_,lw,_,_,_,_,_,_,_,repair⟩ := more z zw
  obtain ⟨_,_,V',Y,Z,q,_,win,_,_,_,_,_,_,_,gq,_,_,pass,_⟩ :=
    repair k i z z z z l ka ia zw zw zw zw lw
  exact ⟨more,q,Y,Z,gq,pass,win.code₀,win.code₁,⟨V',win.move₀⟩,_,win.move₁⟩


#print axioms PairWindow.serviceTraceAtSplit
#print axioms SectionClash.escapeAtSplit
end IU4102.Native

import IU4102ObservationBound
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

theorem rawPosition (raw : RawAddressData w a D) (test : RawTest D k m n u) :
    m ∈ w ∧ n ∈ w := by
  obtain ⟨f,v,df,mv,bit⟩ := test
  obtain ⟨mw,shape⟩ := typed (raw.roster df) mv
  refine ⟨mw,?_⟩
  rcases bit with ⟨zk|lk,nv⟩|⟨⟨i,ik⟩,nv⟩
  · exact (typed (shape.1 zk) nv).1
  · exact (typed (shape.2.2 lk) nv).1
  exact shape.2.1 i ik n nv

theorem sampleRaw (zz : void z) (D k m n u : V) :
    RawTest D k m n u ↔ (Sampled k D m n u ∨ ((∃ i, succ i k) ∧ Sampled k D m n z)) := by
  constructor
  · rintro ⟨f,v,df,mv,h'|⟨sk,nv⟩⟩
    · exact .inl ⟨v,⟨f,df,mv⟩,.inl h'⟩
    exact .inr ⟨sk,v,⟨f,df,mv⟩,.inr ⟨sk,nv,zz⟩⟩
  rintro (⟨v,⟨f,df,mv⟩,h'|⟨sk,nv,_⟩⟩|⟨⟨i,ik⟩,v,⟨f,df,mv⟩,⟨zk|lk,_⟩|⟨sk,nv,_⟩⟩)
  · exact ⟨f,v,df,mv,.inl h'⟩
  · exact ⟨f,v,df,mv,.inr ⟨sk,nv⟩⟩
  · exact (zk i (succMem ik)).elim
  · exact (lk.2 ⟨i,ik⟩).elim
  exact ⟨f,v,df,mv,.inr ⟨sk,nv⟩⟩

def MatchesRead (O h D T : V) : Prop :=
  ∀ l j, val h l j → (row O j D ↔ row O j T)

theorem KeepsWindow.physical (obs : RawObservations w a X O Z N z₀ i₁ i₂ i₃)
    (rd : RawAddressData w a D) (rt : RawAddressData w a T)
    (dx : D ∈ X) (tx : T ∈ X) (gh : maps h b w)
    (bound : ∀ l m n, l ∈ b → ReadsSlot w Z N z₀ i₁ i₂ i₃ k h l m n →
      ∃ r, r ∈ d ∧ PairNumber I z o r m n)
    (keep : KeepsWindow I z o k d D T) : MatchesRead O h D T := by
  intro l j lj
  obtain ⟨lb,jw⟩ := typed gh lj
  obtain ⟨U,ju⟩ := total obs.basis.1 jw
  rcases ((obs.read j U).mp ju).2 with ⟨i,m,n,u,co,_⟩|⟨_,ux⟩
  · refine (obs.coordinate jw co dx).trans (Iff.trans ?_ (obs.coordinate jw co tx).symm)
    by_cases ik : i = k
    · subst i
      by_cases good : m ∈ w ∧ n ∈ w
      · obtain ⟨r,rh,code⟩ := bound l m n lb ⟨good.1,good.2,j,u,lj,co⟩
        rw [sampleRaw obs.plan.root.2 D k m n u,sampleRaw obs.plan.root.2 T k m n u,
            keep.2 r m n u rh code,keep.2 r m n z₀ rh code]
      exact iff_of_false (fun ok => good (rawPosition rd ok)) (fun ok => good (rawPosition rt ok))
    exact ⟨fun ⟨f,v,df,test⟩ => ⟨f,v,(keep.1 i ik f).mp df,test⟩,
      fun ⟨f,v,tf,test⟩ => ⟨f,v,(keep.1 i ik f).mpr tf,test⟩⟩
  subst U
  exact iff_of_true ⟨X,ju,dx⟩ ⟨X,ju,tx⟩


end IU4102.Native

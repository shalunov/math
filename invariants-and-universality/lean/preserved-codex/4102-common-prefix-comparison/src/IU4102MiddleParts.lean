import IU4102ColourRanges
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

structure MiddleParts (w a L W k c₀ c₁ c₂ : V) : Prop where
  left : SharedLabels w a L W k c₀ True
  right : SharedLabels w a L W k c₁ True
  reserve : SharedLabels w a L W k c₂ True
  between : ApartRows c₀ c₁
  away₀ : ApartRows c₀ c₂
  away₁ : ApartRows c₁ c₂

theorem AddressTrees.middleParts (H : ZF V) (trees : AddressTrees w a L W)
    (ad : AD w) (k : V) : ∃ c₀ c₁ c₂, MiddleParts w a L W k c₀ c₁ c₂ := by
  obtain ⟨f,g,h,t⟩ := threeInjections H trees.nats ad
  obtain ⟨c₀,l⟩ := trees.lift H k t.first
  obtain ⟨c₁,r⟩ := trees.lift H k t.second
  obtain ⟨c₂,s⟩ := trees.lift H k t.third
  have a₀ : FibreInjection w a L W k c₀ := ⟨l.slots,trees.liftInj H l t.i₀,fun _ _ => l.together⟩
  have a₁ : FibreInjection w a L W k c₁ := ⟨r.slots,trees.liftInj H r t.i₁,fun _ _ => r.together⟩
  have a₂ : FibreInjection w a L W k c₂ := ⟨s.slots,trees.liftInj H s t.i₂,fun _ _ => s.together⟩
  have fg := trees.liftApart l r t.sep₀₁
  have fh := trees.liftApart l s t.sep₀₂
  have gh := trees.liftApart r s t.sep₁₂
  exact ⟨c₀,c₁,c₂,a₀.part H trees ad a₂ fh,a₁.part H trees ad a₂ gh,
    a₂.part H trees ad a₀ fh.reverse,fg,fh,gh⟩

theorem MiddleParts.bothPrivate (H : ZF V) (trees : AddressTrees w a L W)
    (ad : AD w) (p' : MiddleParts w a L W k c₀ c₁ c₂) (mw : m ∈ w) :
    emb (el w) (fun l => InFibre w a L W k m l ∧
      (¬ ∃ b, val c₀ b l) ∧ (¬ ∃ b, val c₁ b l)) := by
  have inj' : FibreInjection w a L W k c₂ :=
    ⟨p'.reserve.labels,p'.reserve.single,p'.reserve.parent⟩
  obtain ⟨r,gr,ir⟩ := inj'.abundant H trees ad mw
  refine ⟨r,retype gr ?_,ir⟩
  intro b l bl
  obtain ⟨ml,c,cl⟩ := (typed gr bl).2
  exact ⟨ml,fun ⟨d,dl⟩ => p'.away₀ d c l dl cl,fun ⟨d,dl⟩ => p'.away₁ d c l dl cl⟩

structure CrossProjections (w a L W i p₀ p₁ : V) : Prop where
  left : ClassLabels w a L W i p₀ True
  right : ClassLabels w a L W i p₁ True
  grid : ∀ m n, m ∈ w → n ∈ w → Siblings w a L W i m n →
    emb (el w) (fun l => val p₀ l m ∧ val p₁ l n)

theorem numberProjections (H : ZF V) (num : PairNumbering w I z o) :
    ∃ f g, maps f w w ∧ maps g w w ∧ ∀ m n, m ∈ w → n ∈ w →
      ∃ l, l ∈ w ∧ val f l m ∧ val g l n := by
  obtain ⟨f,gf,rf⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (fun i m => ∃ n, PairNumber I z o i m n) (ex (rosterNumberF 3 4 5 2 1 0))
    (push I (push z fun _ => o)) (by intros; simp only [exS,rosterNumberS,push])
    (by
      intro i iw
      obtain ⟨m,n,mw,_,c⟩ := num.decode i iw
      exact ⟨m,mw,fun b => ⟨fun ⟨d,code⟩ => (num.unique i b d m n code c).1,
        fun e' => ⟨n,e'.symm ▸ c⟩⟩⟩)
  obtain ⟨g,gg,rg⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (fun i n => ∃ m, PairNumber I z o i m n) (ex (rosterNumberF 3 4 5 2 0 1))
    (push I (push z fun _ => o)) (by intros; simp only [exS,rosterNumberS,push])
    (by
      intro i iw
      obtain ⟨m,n,_,nw,c⟩ := num.decode i iw
      exact ⟨n,nw,fun b => ⟨fun ⟨d,code⟩ => (num.unique i d b m n code c).2,
        fun e' => ⟨m,e'.symm ▸ c⟩⟩⟩)
  refine ⟨f,g,gf,gg,?_⟩
  intro m n mw nw
  obtain ⟨l,lw,c⟩ := num.encode m n mw nw
  exact ⟨l,lw,(rf l m).mpr ⟨lw,n,c⟩,(rg l n).mpr ⟨lw,m,c⟩⟩


end IU4102.Native

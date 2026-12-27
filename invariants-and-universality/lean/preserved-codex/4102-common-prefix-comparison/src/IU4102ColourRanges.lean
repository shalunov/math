import IU4102SplitCharts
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

structure ThreeInjections (w f g h : V) : Prop where
  first : maps f w w
  second : maps g w w
  third : maps h w w
  i₀ : inj f
  i₁ : inj g
  i₂ : inj h
  sep₀₁ : ApartRows f g
  sep₀₂ : ApartRows f h
  sep₁₂ : ApartRows g h

theorem threeInjections (H : ZF V) (hw : omega w) (ad : AD w) :
    ∃ f g h, ThreeInjections w f g h := by
  obtain ⟨I,gI,rI⟩ := idGraph (A := el w) (B := el w) H ⟨w,fun _ => Iff.rfl⟩ (fun _ xw => xw)
  have iI : inj I := fun k l m km lm => ((rI k m).mp km).2.symm.trans ((rI l m).mp lm).2
  obtain ⟨f,t,gf,gt,fi,ti,apart,_⟩ := splitRows H hw ad gI iI
  obtain ⟨g,h,gg,gh,gi,hi,sep',ig,ih⟩ := splitRows H hw ad gt ti
  refine ⟨f,g,h,gf,gg,gh,fi,gi,hi,?_,?_,sep'⟩
  · intro m n x mx nx
    obtain ⟨l,lx⟩ := ig n x nx
    exact apart m l x mx lx
  · intro m n x mx nx
    obtain ⟨l,lx⟩ := ih n x nx
    exact apart m l x mx lx

theorem ApartRows.reverse (sep' : ApartRows f g) : ApartRows g f :=
  fun m n x mx nx => sep' n m x nx mx

theorem AddressTrees.liftApart (trees : AddressTrees w a L W)
    (l : FibreLift w a L W k f f₀) (r' : FibreLift w a L W k g g₀)
    (sep' : ApartRows f g) : ApartRows f₀ g₀ := by
  intro m n x mx nx
  obtain ⟨_,b,d,_,bd,_,_,xd⟩ := (l.read m x).mp mx
  obtain ⟨_,c,e,_,ce,_,_,xe⟩ := (r'.read n x).mp nx
  exact sep' b c d bd ((trees.digitEq xe xd) ▸ ce)

def FibreInjection (w a L W k f : V) : Prop :=
  maps f w w ∧ inj f ∧ ∀ m n, val f m n → Siblings w a L W k m n

theorem FibreInjection.abundant (H : ZF V) (trees : AddressTrees w a L W)
    (ad : AD w) (inj' : FibreInjection w a L W k f) (mw : m ∈ w) :
    emb (el w) (fun l => InFibre w a L W k m l ∧ ∃ b, val f b l) := by
  obtain ⟨_,_,s⟩ := trees.richRosters H ad k
  apply compose H (s.all m mw)
  obtain ⟨D,dom⟩ := sep H w (Siblings w a L W k m)
    (siblingsF 1 2 3 4 5 6 0) (push w (push a (push L (push W (push k (fun _ => m))))))
    (by intro; simp only [siblingsS,push])
  obtain ⟨r,gr,read⟩ := restrictGraph (C := InFibre w a L W k m)
    (D := fun l => InFibre w a L W k m l ∧ ∃ b, val f b l) H inj'.1 ⟨D,dom⟩
    (fun _ h' => h'.1) (fun b l mb bl =>
      ⟨⟨(typed inj'.1 bl).2,mb.2.trans (inj'.2.2 b l bl)⟩,b,bl⟩)
  exact ⟨r,gr,fun b c e be ce => inj'.2.1 b c e ((read b e).mp be).2 ((read c e).mp ce).2⟩

theorem FibreInjection.part (H : ZF V) (trees : AddressTrees w a L W)
    (ad : AD w) (first : FibreInjection w a L W k f)
    (second : FibreInjection w a L W k g) (sep' : ApartRows f g) :
    SharedLabels w a L W k f True := by
  refine ⟨first.1,first.2.1,first.2.2,fun _ => first.abundant H trees ad,
    fun n => (n trivial).elim,?_⟩
  intro _ m mw
  obtain ⟨r,gr,ir⟩ := second.abundant H trees ad mw
  refine ⟨r,retype gr ?_,ir⟩
  intro b l bl
  obtain ⟨ml,c,cl⟩ := (typed gr bl).2
  exact ⟨ml,fun ⟨d,dl⟩ => sep' d c l dl cl⟩


end IU4102.Native

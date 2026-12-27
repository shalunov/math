import IU4102TrialCylinder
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

theorem passInWord (H : ZF V) (hw : omega w) (ad : AD w) (tests : RealTests w D)
    (gx : maps x w w) (kw : k ∈ w) :
    ∃ y, maps y w w ∧ SameWord x y k ∧ Passes w D y := by
  obtain ⟨g,op,inside,_⟩ := wordCylinder H hw gx kw
  obtain ⟨T,gt,ok⟩ := doubleTests H hw tests op op
  obtain ⟨s,gs,st⟩ := passRealTests H hw ad gt
  obtain ⟨y,sy⟩ := total op.fn gs
  exact ⟨y,(typed op.fn sy).2,inside s y sy,(ok s y y sy sy st).1⟩

def TwoRequirements (A B i U : V) : Prop :=
  ∀ x, x ∈ U ↔ row A i x ∧ row B i x

def twoRequirementsF (A B i U : Nat) : F :=
  .all (iffF (.mem 0 (U+1)) (both (rowF (A+1) (i+1) 0) (rowF (B+1) (i+1) 0)))

theorem twoRequirementsS (s : Nat → V) (A B i U : Nat) :
    sat (twoRequirementsF A B i U) s ↔
      TwoRequirements (s A) (s B) (s i) (s U) := by
  simp only [twoRequirementsF,TwoRequirements,sat,iffS,andS,rowS,push]

theorem intersectTests (H : ZF V) (hw : omega w) (ga : RealTests w A) (gb : RealTests w B) :
    ∃ D, RealTests w D ∧ ∀ x, Passes w D x ↔ Passes w A x ∧ Passes w B x := by
  obtain ⟨D,gD,read⟩ := codedGraph (A := el w)
    (T := fun U => (∀ x, x ∈ U → maps x w w) ∧ RealOpen w U ∧ RealDense w U) H
    ⟨w,fun _ => Iff.rfl⟩ (TwoRequirements A B) (twoRequirementsF 2 3 1 0)
    (push A fun _ => B) (by intros; simp only [twoRequirementsS,push])
    (by
      intro i iw
      obtain ⟨S,is'⟩ := total ga iw
      obtain ⟨T,it⟩ := total gb iw
      obtain ⟨gs,os,ds⟩ := (typed ga is').2
      obtain ⟨_,ot,dt⟩ := (typed gb it).2
      obtain ⟨U,ru⟩ := sep H S (fun x => x ∈ T) (.mem 0 1) (fun _ => T)
        (by intro; simp only [sat,push])
      have test : TwoRequirements A B i U := by
        intro x
        refine (ru x).trans ⟨fun e' => ⟨⟨S,is',e'.1⟩,T,it,e'.2⟩,?_⟩
        rintro ⟨⟨s,si,xs⟩,t,ti,xt⟩
        exact ⟨(unique ga si is') ▸ xs,(unique gb ti it) ▸ xt⟩
      refine ⟨U,⟨fun x xu => gs x ((ru x).mp xu).1,?_,?_⟩,
        fun t => ⟨fun h' => ext H fun x => (h' x).trans (test x).symm,fun e' => e'.symm ▸ test⟩⟩
      · intro x xu
        obtain ⟨s,sw,hs⟩ := os x ((ru x).mp xu).1
        obtain ⟨t,tw,ht⟩ := ot x ((ru x).mp xu).2
        obtain ⟨d,dw,sd,td⟩ := jointLength H hw sw tw
        exact ⟨d,dw,fun y gy pre => (ru y).mpr ⟨hs y gy (pre.cut sd),ht y gy (pre.cut td)⟩⟩
      · intro x k gx kw
        obtain ⟨y,gy,xy,ys⟩ := ds x k gx kw
        obtain ⟨s,sw,hs⟩ := os y ys
        obtain ⟨d,dw,sd,kd⟩ := jointLength H hw sw kw
        obtain ⟨z,gz,yz,zt⟩ := dt y d gy dw
        exact ⟨z,gz,xy.trans (yz.cut kd),(ru z).mpr ⟨hs z gz (yz.cut sd),zt⟩⟩)
  refine ⟨D,gD,?_⟩
  intro x
  have step (i : V) (iw : i ∈ w) : row D i x ↔ row A i x ∧ row B i x := by
    constructor
    · rintro ⟨U,iu,xu⟩
      exact (((read i U).mp iu).2 x).mp xu
    · intro both'
      obtain ⟨U,iu⟩ := total gD iw
      exact ⟨U,iu,(((read i U).mp iu).2 x).mpr both'⟩
  exact ⟨fun h' => ⟨fun i iw => ((step i iw).mp (h' i iw)).1,fun i iw => ((step i iw).mp (h' i iw)).2⟩,
    fun h' i iw => (step i iw).mpr ⟨h'.1 i iw,h'.2 i iw⟩⟩

theorem freeExtension (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (ad : AD w) (tests : RealTests w D)
    (gx : maps x w w) (kw : k ∈ w) :
    ∃ y, maps y w w ∧ SameWord x y k ∧ Passes w D y ∧ FreeColumns w I z o y := by
  obtain ⟨T,gT,read⟩ := trialTests H hw num
  obtain ⟨S,gS,rs⟩ := intersectTests H hw tests gT
  obtain ⟨y,gy,xy,sy⟩ := passInWord H hw ad gS gx kw
  obtain ⟨dy,ty⟩ := (rs y).mp sy
  exact ⟨y,gy,xy,dy,(read y gy).mp ty⟩


end IU4102.Native

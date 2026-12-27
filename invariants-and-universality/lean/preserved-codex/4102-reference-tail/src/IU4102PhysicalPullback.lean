import IU4102IndependentDisagreement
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


theorem PhysicalChart.sectionGraph (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) :
    ∃ h, graph h (el X) (RealStream w) ∧ ∀ D x, val h D x → val p x D := by
  obtain ⟨h,gh,read⟩ := codedGraph (A := el X) (T := RealStream w) H ⟨X,fun _ => Iff.rfl⟩
    (SectionCode w I z o N) (sectionCodeF 2 3 4 5 6 1 0)
    (push w (push I (push z (push o fun _ => N)))) (by intros; simp only [sectionCodeS,push])
    (by
      intro D dx
      obtain ⟨x,_,sx⟩ := chart.sectionCode H hw num bank dx
      exact ⟨x,sx.1,fun y => ⟨fun sy => graphValUnique H sy.1 sx.1 fun j v =>
        (sy.2 j v).trans (sx.2 j v).symm,fun eq => eq.symm ▸ sx⟩⟩)
  refine ⟨h,gh,?_⟩
  intro D x dx
  obtain ⟨y,yd,sy⟩ := chart.sectionCode H hw num bank (typed gh dx).1
  exact (unique gh ((read D y).mpr ⟨(typed gh dx).1,sy⟩) dx) ▸ yd

theorem StreamProduct.combine (H : ZF V) (hw : omega w) (prod : StreamProduct w u v)
    (l : graph f (RealStream w) (RealStream w)) (r' : graph h (RealStream w) (RealStream w)) :
    ∃ m, graph m (RealStream w) (RealStream w) ∧ ∀ x y, val m x y ↔ maps x w w ∧
      ∃ b c, val f x b ∧ val h x c ∧ val u y b ∧ val v y c := by
  exact codedGraph (A := RealStream w) (T := RealStream w) H (graphSpace H w w)
    (fun x y => ∃ b c, val f x b ∧ val h x c ∧ val u y b ∧ val v y c)
    (ex (ex (both (valF 4 3 1) (both (valF 5 3 0) (both (valF 6 2 1) (valF 7 2 0))))))
    (push f (push h (push u fun _ => v))) (by intros; simp only [exS,andS,valS,push])
    (by
      intro x gx
      obtain ⟨b,xb⟩ := total l gx
      obtain ⟨c,xc⟩ := total r' gx
      obtain ⟨y,yb,yc⟩ := prod.pair b c (typed l xb).2 (typed r' xc).2
      refine ⟨y,(typed prod.fst yb).1,fun t => ⟨?_,fun eq => ⟨b,c,xb,xc,eq.symm ▸ yb,eq.symm ▸ yc⟩⟩⟩
      rintro ⟨b',c',xb',xc',tb,tc⟩
      exact prod.uniquePair H hw ((unique l xb' xb) ▸ tb) ((unique r' xc' xc) ▸ tc) yb yc)

structure PairPullback (w p₀ p₁ u₀ u₁ m : V) : Prop where
  fn : graph m (RealStream w) (RealStream w)
  pull : ∀ x y D T, val m x y → val u₀ x D → val u₁ x T → val p₀ y D ∧ val p₁ y T

theorem IndependentChart.pullback (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j) (ka : sub k a)
    (pair' : IndependentChart w X p u v S g p₀ p₁) (ch : RawChart w X u₀ u₁)
    (below : ∀ x D T, val u₀ x D → val u₁ x T → RawBelow D T k) :
    ∃ m, PairPullback w p₀ p₁ u₀ u₁ m := by
  obtain ⟨h,gh,read⟩ := chart.sectionGraph H hw num bank
  obtain ⟨f₀,gf₀,ef₀⟩ := chain H ch.1 gh
  obtain ⟨f₁,gf₁,ef₁⟩ := chain H ch.2 gh
  obtain ⟨m,gm,em⟩ := pair'.splice.product.combine H hw gf₀ gf₁
  refine ⟨m,gm,?_⟩
  intro x y D T xy xd xt
  obtain ⟨_,b,c,xb,xc,yb,yc⟩ := (em x y).mp xy
  obtain ⟨D',xd',db⟩ := (ef₀ x b).mp xb
  obtain ⟨T',xt',tc⟩ := (ef₁ x c).mp xc
  have ed := unique ch.1 xd' xd
  have et := unique ch.2 xt' xt
  subst D'; subst T'
  obtain ⟨yd,ev⟩ := pair'.evaluate H hw num bank chart mask ka yb yc (read D b db) (read T c tc)
  obtain ⟨U',yu⟩ := total pair'.graphs.2 (typed pair'.graphs.1 yd).1
  obtain ⟨pre,post⟩ := ev U' yu
  have rt := (chart.space _).mp (typed ch.2 xt).2
  have ru := (chart.space _).mp (typed pair'.graphs.2 yu).2
  have eq : T = U' := by
    apply graphValUnique H rt.family ru.family
    intro i z'
    by_cases ik : i ∈ k
    · exact (below x D T xd xt i ik z').symm.trans (pre i ik z')
    by_cases ia : i ∈ a
    · exact post i ia ik z'
    exact iff_of_false (fun h' => ia (typed rt.family h').1) (fun h' => ia (typed ru.family h').1)
  exact ⟨yd,eq.symm ▸ yu⟩

theorem PairPullback.test (ch : RawChart w X p₀ p₁) (src : RawChart w X u₀ u₁)
    (pb : PairPullback w p₀ p₁ u₀ u₁ m) (xy : val m x y) (t f : V) :
    PairHit t f p₀ p₁ y ↔ PairHit t f u₀ u₁ x := by
  obtain ⟨D,xd⟩ := total src.1 (typed pb.fn xy).1
  obtain ⟨T,xt⟩ := total src.2 (typed pb.fn xy).1
  obtain ⟨yd,yt⟩ := pb.pull x y D T xy xd xt
  exact ⟨fun ok => ⟨D,T,xd,xt,ok.read ch yd yt⟩,fun ok => ⟨D,T,yd,yt,ok.read src xd xt⟩⟩

end IU4102.Native

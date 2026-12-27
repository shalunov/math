import IU4102MatchSyntax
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


theorem PatchRow.openDense (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (prod : StreamProduct w u v) (uniqueJ : inj J) (tests : RealTests w D)
    (read : PatchRow w I z o J u v D l T) :
    (∀ x, x ∈ T → maps x w w) ∧ RealOpen w T ∧ RealDense w T := by
  refine ⟨fun x xt => ((read x).mp xt).1,?_⟩
  by_cases active : ∃ n b h g, PatchIndex w I z o J l n b h g
  · obtain ⟨n,b,h,g,code⟩ := active
    obtain ⟨f,op,rf⟩ := prod.patchOperator H hw code.2.2.1 code.2.2.2.1 code.2.2.2.2
    have yes : ∀ x y, val f x y → row D n y → x ∈ T := by
      intro x y xy ok
      refine (read x).mpr ⟨(typed op.fn xy).1,?_⟩
      intro n' b' h' g' code'
      obtain ⟨rfl,rfl,_,rfl,rfl⟩ := code.1.unique num uniqueJ code'.1
      exact ⟨y,(rf _ _).mp xy,ok⟩
    constructor
    · intro x xt
      obtain ⟨y,patch,hit⟩ := ((read x).mp xt).2 n b h g code
      obtain ⟨d,dw,go⟩ := op.pullOpen tests ((rf _ _).mpr patch) hit
      refine ⟨d,dw,?_⟩
      intro r gr same
      obtain ⟨s,rs⟩ := total op.fn gr
      exact yes _ _ rs (go r s rs same)
    intro x k gx kw
    obtain ⟨r,s,rs,pre,hit⟩ := op.pullDense tests code.2.1 gx kw
    exact ⟨r,(typed op.fn rs).1,pre,yes _ _ rs hit⟩
  have all' (x : V) (gx : maps x w w) : x ∈ T :=
    (read x).mpr ⟨gx,fun n b h g ix => (active ⟨n,b,h,g,ix⟩).elim⟩
  obtain ⟨d,dw,_⟩ := hw.1.1
  exact ⟨fun _ _ => ⟨d,dw,fun y gy _ => all' y gy⟩,
    fun x k gx _ => ⟨x,gx,SameWord.refl x k,all' x gx⟩⟩

def PatchTests (w u v D A : V) : Prop :=
  ∀ n b x y, n ∈ w → b ∈ w → maps x w w → maps y w w →
    ∃ l, l ∈ w ∧ ∀ r t, row A l r → PatchPair w u v b x y r t → row D n t

theorem StreamProduct.patchTests (H : ZF V) (hw : omega w) (ad : AD w)
    (num : PairNumbering w I z o) (prod : StreamProduct w u v) (tests : RealTests w D) :
    ∃ A, RealTests w A ∧ PatchTests w u v D A := by
  obtain ⟨J,gJ,ij⟩ := historyIndex H hw ad
  obtain ⟨R,rs⟩ := graphSpace H w w
  obtain ⟨A,ga,read⟩ := codedGraph (A := el w)
    (T := fun U => (∀ x, x ∈ U → maps x w w) ∧ RealOpen w U ∧ RealDense w U) H
    ⟨w,fun _ => Iff.rfl⟩ (PatchRow w I z o J u v D) (patchRowF 2 3 4 5 6 7 8 9 1 0)
    (push w (push I (push z (push o (push J (push u (push v (fun _ => D))))))))
    (by intros; simp only [patchRowS,push])
    (by
      intro l _
      obtain ⟨T,rt⟩ := sep H R (PatchDemand w I z o J u v D l)
        (patchDemandF 1 2 3 4 5 6 7 8 9 0)
        (push w (push I (push z (push o (push J (push u (push v (push D (fun _ => l)))))))))
        (by intro; simp only [patchDemandS,push])
      have rd : PatchRow w I z o J u v D l T := fun x => (rt x).trans (and_congr (rs x) Iff.rfl)
      exact ⟨T,rd.openDense H hw num prod ij tests,fun U => ⟨fun h' =>
        ext H fun x => (h' x).trans (rd x).symm,fun eq => eq.symm ▸ rd⟩⟩)
  refine ⟨A,ga,?_⟩
  intro n b x y nw bw gx gy
  obtain ⟨h,xh⟩ := pastExists H x b
  obtain ⟨g,yg⟩ := pastExists H y b
  have xb : SameWord h x b := fun _ _ nb => (valPast xh).trans (and_iff_right nb)
  have yb : SameWord g y b := fun _ _ nb => (valPast yg).trans (and_iff_right nb)
  have sub := (omegaOrd H hw).1 b bw
  obtain ⟨l,lw,code⟩ := num.request gJ nw bw bw (pastMaps gx sub xh) (pastMaps gy sub yg)
  obtain ⟨f,op,ev⟩ := prod.patchOperator H hw bw (h := h) (g := g) ⟨x,gx,xb⟩ ⟨y,gy,yb⟩
  refine ⟨l,lw,?_⟩
  rintro r t ⟨U,lu,ru⟩ ⟨c,d,p,q,rc,rd,tp,tq,hp,gq⟩
  obtain ⟨s,patch,hit⟩ := ((((read _ _).mp lu).2 r).mp ru).2 n b h g
    ⟨code,nw,bw,⟨x,gx,xb⟩,⟨y,gy,yb⟩⟩
  have trim : ∀ {j k m a : V}, SameWord j k b → FixedHead w k b m a → FixedHead w j b m a := by
    intro j k m a jk fix
    refine ⟨fix.1,fun r v => (fix.2 r v).trans (or_congr ?_ Iff.rfl)⟩
    exact ⟨fun rv => ⟨rv.1,(jk _ _ rv.1).mpr rv.2⟩,fun rv => ⟨rv.1,(jk _ _ rv.1).mp rv.2⟩⟩
  have rt := (ev r t).mpr ⟨c,d,p,q,rc,rd,tp,tq,trim xb hp,trim yb gq⟩
  exact unique op.fn ((ev _ _).mpr patch) rt ▸ hit


end IU4102.Native

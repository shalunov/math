import IU4102MatchGreedy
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

theorem GreedyRun.causal (H : ZF V) (hw : omega w) (gr : maps r w w)
    (left : GreedyRun w P r x) (right' : GreedyRun w P s y)
    (dw : d ∈ w) (rs : SameWord r s d) : SameWord x y d := by
  suffices all' : ∀ j, j ∈ w → sub j d → SameWord x y j from all' d dw (fun _ t => t)
  refine stepInduction H hw (fun j => sub j d → SameWord x y j)
    (.imp (subF 0 1) (internalSameWordF 2 3 0)) (push d (push x (fun _ => y)))
    (by intro; simp only [sat,subS,internalSameWordS,push]) ?_ ?_
  · exact fun j _ zj _ n _ nj => (zj _ nj).elim
  intro i j iw _ ij prev jd
  have same := prev (fun _ ni => jd _ ((ij _).mpr (.inl ni)))
  intro n v nj
  rcases (ij _).mp nj with ni|rfl
  · exact same _ _ ni
  obtain ⟨a,xa⟩ := total left.1 iw
  obtain ⟨b,yb⟩ := total right'.1 iw
  obtain ⟨h,ph⟩ := pastExists H x n
  have pre : SameWord h x n := fun _ _ ni => (valPast ph).trans (and_iff_right ni)
  obtain ⟨m,_,pick⟩ := greedyStep H hw P gr n iw h (pastMaps left.1 ((omegaOrd H hw).1 _ iw) ph)
  have eq₀ := (pick _ (typed left.1 xa).2).mp
    ((left.2 n iw a xa).transport pre.symm (fun _ => Iff.rfl))
  have eq₁ := (pick _ (typed right'.1 yb).2).mp
    ((right'.2 n iw b yb).transport (pre.trans same).symm (fun _ => (rs _ _ (jd _ nj)).symm))
  subst a b
  exact ⟨fun xv => unique left.1 xa xv ▸ yb,fun yv => unique right'.1 yb yv ▸ xa⟩

theorem GreedyRun.approx (H : ZF V) (hw : omega w) (space : ∀ y, y ∈ P → maps y w w)
    (nonempty : ∃ y, y ∈ P) (run : GreedyRun w P r x) :
    ∀ d, d ∈ w → ∃ y, y ∈ P ∧ SameWord y x d := by
  refine stepInduction H hw (fun d => ∃ y, y ∈ P ∧ SameWord y x d)
    (ex (both (.mem 0 2) (internalSameWordF 0 3 1))) (push P (fun _ => x))
    (by intro; simp only [exS,andS,sat,internalSameWordS,push]) ?_ ?_
  · intro i _ zi
    obtain ⟨y,yp⟩ := nonempty
    exact ⟨y,yp,fun _ _ ni => (zi _ ni).elim⟩
  rintro i j iw _ ij ⟨z,zp,zx⟩
  obtain ⟨m,xm⟩ := total run.1 iw
  obtain ⟨n,zn⟩ := total (space _ zp) iw
  have allow : AllowsDigit P x i m := by
    rcases (run.2 i iw m xm).2 with ⟨_,ok⟩|⟨_,⟨ok,_⟩|⟨bad,_⟩⟩
    · exact ok
    · exact ok
    exact (bad ⟨n,(typed (space _ zp) zn).2,z,zp,zx.symm,zn⟩).elim
  obtain ⟨y,yp,xy,ym⟩ := allow
  refine ⟨y,yp,?_⟩
  intro l v lj
  rcases (ij _).mp lj with li|rfl
  · exact (xy _ _ li).symm
  exact ⟨fun yv => unique (space _ yp) ym yv ▸ xm,fun xv => unique run.1 xm xv ▸ ym⟩

theorem GreedyRun.uniqueOutput (H : ZF V) (hw : omega w) (gr : maps r w w)
    (left : GreedyRun w P r x) (right' : GreedyRun w P r y) : x = y := by
  apply graphValUnique H left.1 right'.1
  intro i v
  by_cases iw : i ∈ w
  · obtain ⟨j,jw,ij⟩ := hw.1.2 i iw
    exact left.causal H hw gr right' jw (SameWord.refl r j) i v (succMem ij)
  exact iff_of_false (fun h => iw (typed left.1 h).1) (fun h => iw (typed right'.1 h).1)

theorem greedyMap (H : ZF V) (hw : omega w) (P : V) :
    ∃ f, graph f (RealStream w) (RealStream w) ∧
      (∀ r y, val f r y ↔ maps r w w ∧ GreedyRun w P r y) ∧
      ∀ r, maps r w w → r ∈ P → val f r r := by
  obtain ⟨f,gf,read⟩ := codedGraph (A := RealStream w) (T := RealStream w) H (graphSpace H w w)
    (GreedyRun w P) (greedyRunF 2 3 1 0) (push w (fun _ => P))
    (by intros; simp only [greedyRunS,push]) (by
      intro r gr
      obtain ⟨y,run⟩ := greedyRun H hw P gr
      exact ⟨y,run.1,fun z' => ⟨fun good => good.uniqueOutput H hw gr run,fun eq => eq.symm ▸ run⟩⟩)
  refine ⟨f,gf,read,?_⟩
  intro r gr rp
  exact (read r r).mpr ⟨gr,gr,fun i _ m im =>
    ⟨(typed gr im).2,.inl ⟨im,r,rp,SameWord.refl _ _,im⟩⟩⟩


end IU4102.Native

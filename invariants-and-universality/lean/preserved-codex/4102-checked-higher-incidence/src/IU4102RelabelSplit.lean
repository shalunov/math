import IU4102OpenImageTests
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



theorem SplitChart.relabel (H : ZF V) (hw : omega w) (ad : AD w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ka : k ∈ a)
    (src : SplitChart w I z o a D₂ k h X u₂) (dst : SplitChart w I z o a D₂ k h₀ X v)
    (isrc : inj h) (idst : inj h₀) (tests : RealTests w U) :
    DirectCoverage w U v v u₂ u₂ := by
  obtain ⟨T,gt,wire⟩ := residualWire H hw num bank ad dst.slots idst k tests
  obtain ⟨R',hr⟩ := graphSpace H w w
  obtain ⟨Z',hz⟩ := sep H R' (fun b => ¬ EndpointLift w U v v u₂ u₂ b)
    (.imp (endpointLiftF 1 2 3 3 4 4 0) .bot) (push w (push U (push v (fun _ => u₂))))
    (by intro; simp only [sat,Not,endpointLiftS,push])
  rcases windowOrResidual H hw ad Z' with ⟨r,d,gr,dw,A,ga,no⟩|⟨A,ga,miss⟩
  · obtain ⟨x,b,gx,gb,px,pb,rb,al⟩ := wireMatching H hw num bank ad src.slots isrc k gt ga gr dw
    obtain ⟨c,gc,pc,ar⟩ := wire x gx px
    obtain ⟨Y,by'⟩ := total src.chart gb
    obtain ⟨Z,cz⟩ := total dst.chart gc
    obtain ⟨D,xd⟩ := total chart.fn gx
    have eq : Y = Z := by
      apply graphValUnique H ((chart.space Y).mp (typed src.chart by').2).family
        ((chart.space Z).mp (typed dst.chart cz).2).family
      intro i f
      by_cases ik : i = k
      · subst i
        exact (al.atRank H hw num bank chart src ka xd by' f).symm.trans
          (ar.atRank H hw num bank chart dst ka xd cz f)
      exact (src.away by' ik f).symm.trans (dst.away cz ik f)
    cases eq
    exact (((hz b).mp (no b gb rb pb)).2 ⟨c,Y,Y,gc,pc,by',by',cz,cz⟩).elim
  exact ⟨A,ga,fun b gb pb => Classical.byContradiction fun bad =>
    miss b gb pb ((hz b).mpr ⟨(hr b).mpr gb,bad⟩)⟩

structure SingletonWing (w a L W I z o X k c₃ c₀ D₀ D₂ u₀ u₂ : V) : Prop where
  charts : ∃ f g h, inj f ∧ WingLabels w c₃ c₀ f g h ∧
    SplitChart w I z o a D₀ k h X u₀ ∧ SplitChart w I z o a D₂ k f X u₂
  side : SharedLabels w a L W k c₃ False
  mid : SharedLabels w a L W k c₀ True

theorem SingletonWing.determined (H : ZF V) (chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a)
    (l : SingletonWing w a L W I z o X k c₃ c₀ D₀ D₂ u₀ u₂)
    (r' : SingletonWing w a L W I z o X k c₃ c₀ D₀ D₂ V₀ V₁)
    (bx : val u₀ b x) (bz : val u₂ b z₀) (cy : val V₀ c y) (cz : val V₁ c z₀) :
    x = y := by
  obtain ⟨_,_,_,_,wing,L₀,L₂⟩ := l.charts
  obtain ⟨_,_,_,_,wing',R₀,R₂⟩ := r'.charts
  have ls := L₀.shared ka L₂ l.mid wing bx bz
  have rs := R₀.shared ka R₂ r'.mid wing' cy cz
  have rx := (chart.space x).mp (typed L₀.chart bx).2
  have ry := (chart.space y).mp (typed R₀.chart cy).2
  apply graphValUnique H rx.family ry.family
  intro i f
  by_cases ik : i = k
  · subst i
    refine rawByCells H rx ry ka ?_ f
    intro m t mw mt
    obtain ⟨d,dm⟩ := l.side.limited id m mw
    obtain ⟨n,dn⟩ := total l.mid.labels (typed l.side.labels dm).1
    have sh : SharedIndex c₃ c₀ m n := ⟨d,dm,dn⟩
    exact (rs m n sh t).mpr ((ls m n sh t).mp mt)
  exact (L₀.away bx ik f).symm.trans (R₀.away cy ik f)

theorem SingletonWing.relabel (H : ZF V) (hw : omega w) (ad : AD w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ka : k ∈ a)
    (src : SingletonWing w a L W I z o X k c₃ c₀ D₀ D₂ u₀ u₂)
    (dst : SingletonWing w a L W I z o X k c₃ c₀ D₀ D₂ V₀ V₁)
    (tests : RealTests w U) : DirectCoverage w U V₀ V₁ u₀ u₂ := by
  obtain ⟨_,_,_,isrc,_,l,m⟩ := src.charts
  obtain ⟨_,_,_,idst,_,l',m'⟩ := dst.charts
  obtain ⟨A,ga,lift'⟩ := m.relabel H hw ad num bank chart ka m' isrc idst tests
  refine ⟨A,ga,?_⟩
  intro b gb pb
  obtain ⟨c,z₀,_,gc,pc,bz,_,cz,_⟩ := lift' b gb pb
  obtain ⟨x,bx⟩ := total l.chart gb
  obtain ⟨y,cy⟩ := total l'.chart gc
  cases src.determined H chart ka dst bx bz cy cz
  exact ⟨c,x,z₀,gc,pc,bx,bz,cy,cz⟩

end IU4102.Native

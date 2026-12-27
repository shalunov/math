import IU4102FibreSnap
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


theorem PhysicalChart.snapped (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (xd : val p x D) (sn : Snap w I z o N x y r) : val p r D := by
  obtain ⟨T,rt⟩ := total chart.fn sn.1
  exact (chart.same H hw num bank xd rt (fun _ jw => sn.profile jw)).symm ▸ rt

theorem PhysicalChart.snapLift (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (xd : val p x D) (snap : SnapMap w I z o N x g)
    (yr : val g y r) (kw : k ∈ w) (sd : val p s D) (eq : SameWord r s k) :
    ∃ t, val g t s ∧ SameWord y t k := by
  obtain ⟨gy,sn⟩ := (snap.read y r).mp yr
  obtain ⟨t,gt,h'⟩ := fixedHead H gy k (typed chart.fn sd).1
  have joint := (h' t).mpr rfl
  obtain ⟨u,tu⟩ := total snap.fn gt
  have sn' := ((snap.read t u).mp tu).2
  suffices e' : u = s from ⟨t,e' ▸ tu,joint.head⟩
  apply graphValUnique H sn'.1 (typed chart.fn sd).1
  intro j d
  by_cases jk : j ∈ k
  · exact (sn.continuous sn' ((omegaOrd H hw).1 k kw) joint.head j d jk).symm.trans (eq j d jk)
  by_cases jw : j ∈ w
  · have pr := (chart.profile H hw num bank xd sd j).trans
      (digitProfileOfVal (fun v => (joint.tail jk v).symm))
    exact (sn'.pass jw pr d).trans (joint.tail jk d)
  exact iff_of_false (fun jd => jw (typed sn'.1 jd).1) (fun jd => jw (typed (typed chart.fn sd).1 jd).1)

theorem PhysicalChart.snapTests (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (xd : val p x D) (snap : SnapMap w I z o N x g)
    (tests : RealTests w A) (rich : RichFibre w p A D) :
    ∃ T, RealTests w T ∧ ∀ y r, val g y r → Passes w T y → Passes w A r := by
  obtain ⟨Z,hZ⟩ := graphSpace H w w
  obtain ⟨T,gT,eT⟩ := codedGraph (A := el w)
    (T := fun U => (∀ x, x ∈ U → maps x w w) ∧ RealOpen w U ∧ RealDense w U) H
    ⟨w,fun _ => Iff.rfl⟩ (DoubleSet w A g g) (doubleSetF 2 3 4 4 1 0)
    (push w (push A fun _ => g)) (by intros; simp only [doubleSetS,push])
    (by
      intro i iw
      obtain ⟨U,rU⟩ := sep H Z (DoubleTest w A g g i) (doubleTestF 1 2 3 3 4 0)
        (push w (push A (push g fun _ => i))) (by intro; simp only [doubleTestS,push])
      have read : DoubleSet w A g g i U := fun y => (rU y).trans
        (and_iff_right_of_imp fun b => (hZ y).mpr b.1)
      refine ⟨U,⟨fun y yu => ((read y).mp yu).1,?_,?_⟩,
        fun V' => ⟨fun h => ext H fun y => (h y).trans (read y).symm,fun e' => e'.symm ▸ read⟩⟩
      · intro y yu
        obtain ⟨_,r,_,yr,_,⟨B,ib,rb⟩,_⟩ := (read y).mp yu
        obtain ⟨k,kw,op⟩ := (typed tests ib).2.2.1 r rb
        refine ⟨k,kw,?_⟩
        intro t gt eq
        obtain ⟨s,ts⟩ := total snap.fn gt
        have eq' := ((snap.read y r).mp yr).2.continuous ((snap.read t s).mp ts).2
          ((omegaOrd H hw).1 k kw) eq
        have ok : row A i s := ⟨B,ib,op s (typed snap.fn ts).2 eq'⟩
        exact (read t).mpr ⟨gt,s,s,ts,ts,ok,ok⟩
      intro y k gy kw
      obtain ⟨r,yr⟩ := total snap.fn gy
      have rd := chart.snapped H hw num bank xd ((snap.read y r).mp yr).2
      obtain ⟨h,rh⟩ := pastExists H r k
      obtain ⟨s,sd,hs,ok⟩ := rich i r k h iw rd kw rh
      have sh := pastEq H (typed chart.fn sd).1 (pastMaps (typed snap.fn yr).2
        ((omegaOrd H hw).1 k kw) rh) hs
      have eq : SameWord r s k := fun n m nk => ⟨fun nr => valSub hs ((valPast rh).mpr ⟨nk,nr⟩),
        fun ns => valSub (pastSub rh) ((valPast sh).mpr ⟨nk,ns⟩)⟩
      obtain ⟨t,ts,word⟩ := chart.snapLift H hw num bank xd snap yr kw sd eq
      have gt := (typed snap.fn ts).1
      exact ⟨t,gt,word,(read t).mpr ⟨gt,s,s,ts,ts,ok,ok⟩⟩)
  refine ⟨T,gT,?_⟩
  intro y r yr py i iw
  obtain ⟨U,iu,yu⟩ := py i iw
  obtain ⟨_,s,_,ys,_,ok,_⟩ := (((eT i U).mp iu).2 y).mp yu
  exact (unique snap.fn ys yr) ▸ ok

theorem PhysicalChart.residualDiagrams (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ad : AD w) (tests : RealTests w A) :
    ∃ T, DiagramTests w I z o N X T ∧
      ∀ D, D ∈ X → Passes w T D → ∃ r, val p r D ∧ Passes w A r := by
  obtain ⟨T,gT,rich⟩ := chart.richDiagrams H hw num bank ad tests
  refine ⟨T,gT,?_⟩
  intro D dx pass
  obtain ⟨x,xd⟩ := chart.onto H hw num bank D dx
  obtain ⟨g,snap⟩ := snapMap H (typed chart.fn xd).1 I z o N
  obtain ⟨U,gU,read⟩ := chart.snapTests H hw num bank xd snap tests (rich D pass)
  obtain ⟨y,gy,py⟩ := passRealTests H hw ad gU
  obtain ⟨r,yr⟩ := total snap.fn gy
  exact ⟨r,chart.snapped H hw num bank xd ((snap.read y r).mp yr).2,read y r yr py⟩

end IU4102.Native

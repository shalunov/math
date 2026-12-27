import IU4102ComeagerCut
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


theorem FixedDiagram.observerComeagerCuts (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D) (ls : MapList X R a θ F₀) :
    ∃ J, graph J (el θ) (fun j => le j a) ∧
      ∀ i f j, val F₀ i f → (val J i j ↔ ComeagerCut w I z o N X R t a f j) := by
  obtain ⟨J,gJ,read⟩ := codedGraph (A := el θ) (T := fun j => le j a)
    H ⟨θ,fun _ => Iff.rfl⟩
    (fun i j => ∃ f, val F₀ i f ∧ ComeagerCut w I z o N X R t a f j)
    (ex (both (valF 12 2 0) (comeagerCutF 3 4 5 6 7 8 9 10 11 0 1)))
    (push w (push I (push z (push o (push N (push X (push R (push t (push a (fun _ => F₀))))))))))
    (by intros; simp only [exS,andS,valS,comeagerCutS,push]) (by
      intro i it
      obtain ⟨f,fi⟩ := total ls.1 it
      obtain ⟨j,cut,eq⟩ := data.comeagerCut H hw ha num bank chart gt rt (ls.2 i f fi)
      refine ⟨j,cut.1,fun d => ⟨?_,fun e' => ⟨f,fi,(eq d).mpr e'⟩⟩⟩
      rintro ⟨b,bi,other⟩
      exact (eq d).mp ((unique ls.1 bi fi) ▸ other))
  refine ⟨J,gJ,?_⟩
  intro i f j fi
  rw [read]
  refine ⟨?_,fun cut => ⟨(typed ls.1 fi).1,f,fi,cut⟩⟩
  rintro ⟨_,b,bi,cut⟩
  exact (unique ls.1 bi fi) ▸ cut

theorem FixedDiagram.independentImplication (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w) (obs : RawObservations w a X O Z N₀ z₀ i₁ i₂ i₃)
    (zz : void z₁) (tr : ∀ l n r, rel L l n r → TripleRank w a z₁ r)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (ka : k ∈ a)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D) (gf : fam f (cls (el X) (meet R a))) (pair' : IndependentChart w X p u v S g p₀ p₁)
    (hits : ResidualHit w t f p₀ p₁) : GenericAgreement w I z o N X R t f k := by
  obtain ⟨s,D,T,ref',good⟩ := pair'.residual H hw ad num chart hits
  have agree := data.agreementOnPrefixes H hw ha lad tw ad obs zz tr num bank chart mask ka
    gt rt gf ref' good
  obtain ⟨U,gU,read⟩ := chart.residualDiagrams H hw num bank ad good.tests
  refine ⟨U,gU,?_⟩
  intro D₀ D₁ dx dy pd pt same
  obtain ⟨x,xd,px⟩ := read D₀ dx pd
  obtain ⟨y,yt,py⟩ := read D₁ dy pt
  exact agree x y D₀ D₁ xd yt px py same

theorem FixedDiagram.independentObstruction (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w) (obs : RawObservations w a X O Z N₀ z₀ i₁ i₂ i₃)
    (zz : void z₁) (tr : ∀ l n r, rel L l n r → TripleRank w a z₁ r)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (cut : ComeagerCut w I z o N X R t a f j) (kj : k ∈ j)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D) (gf : fam f (cls (el X) (meet R a))) (pair' : IndependentChart w X p u v S g p₀ p₁) :
    ¬ ResidualHit w t f p₀ p₁ := by
  intro hits
  exact cut.2.2 k kj (data.independentImplication H hw ha lad tw ad obs zz tr num bank chart mask
    (subOfLe ha cut.1 k kj) gt rt gf pair' hits)

theorem FixedDiagram.independentWitness (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w) (obs : RawObservations w a X O Z N₀ z₀ i₁ i₂ i₃)
    (zz : void z₁) (tr : ∀ l n r, rel L l n r → TripleRank w a z₁ r)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (cut : ComeagerCut w I z o N X R t a f j) (kj : k ∈ j)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D) (gf : fam f (cls (el X) (meet R a))) (pair' : IndependentChart w X p u v S g p₀ p₁)
    (tests : RealTests w T) :
    ∃ r D₀ D₁, maps r w w ∧ Passes w T r ∧ val p₀ r D₀ ∧ val p₁ r D₁ ∧
      RawBelow D₀ D₁ k ∧ ¬ Observed t f D₀ D₁ := by
  have no := data.independentObstruction H hw ha lad tw ad obs zz tr num bank chart mask cut kj gt rt gf pair'
  apply Classical.byContradiction
  intro bad
  refine no ⟨T,tests,?_⟩
  intro r gr pass
  obtain ⟨D₀,rd⟩ := total pair'.graphs.1 gr
  obtain ⟨D₁,rt'⟩ := total pair'.graphs.2 gr
  have pre := ((pair'.coverage H hw num bank chart mask (ha.1 k (subOfLe ha cut.1 k kj))
    D₀ D₁).mp ⟨r,rd,rt'⟩).2.2
  exact ⟨D₀,D₁,rd,rt',Classical.byContradiction fun miss =>
    bad ⟨r,D₀,D₁,gr,pass,rd,rt',pre,miss⟩⟩

end IU4102.Native

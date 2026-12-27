import IU4102IndependentObstruction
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


/-- Player II has no opening move. Its reply tests work over the whole space. -/
theorem windowOrResidual (H : ZF V) (hw : omega w) (ad : AD w) (A : V) :
    (∃ x k, maps x w w ∧ k ∈ w ∧ HoldsOn w x k (fun y => y ∈ A)) ∨
      ∃ D, RealTests w D ∧ ∀ y, maps y w w → Passes w D y → y ∉ A := by
  obtain ⟨z,zw,zz⟩ := hw.1.1
  obtain ⟨J,gJ,injJ⟩ := historyIndex H hw ad
  have index : MoveIndex w J := ⟨gJ,injJ⟩
  obtain ⟨X,hX⟩ := graphSpace H w w
  obtain ⟨U,e'⟩ := sep H X (fun r => ∃ x, x ∈ A ∧ maps x w w ∧ TraceAgrees J r x)
    (ex (both (.mem 0 2) (both (mapsF 0 3 3) (traceAgreesF 4 1 0))))
    (push A (push w fun _ => J)) (by intro; simp only [exS,andS,sat,mapsS,traceAgreesS,push])
  obtain ⟨T,s,trn,gs,win⟩ := ad U (fun r h => (hX r).mp ((e' r).mp h).1)
  obtain ⟨D,tests,read⟩ := index.tests H hw gs
  rcases win with first|second
  · obtain ⟨x,k,gx,kw,init⟩ := index.startingWord H hw zw zz gs z
    refine .inl ⟨x,k,gx,kw,D,tests,?_⟩
    intro y gy eq pass
    obtain ⟨r,gr,run,tr⟩ := followTrace H hw zz trn gs ((read y gy).mp pass) (init y eq)
    have obey' : obey w T s r True := fun i iw it =>
      run i iw ⟨fun _ => rfl,fun _ => it.mpr trivial⟩
    obtain ⟨_,v,va,gv,tv⟩ := (e' r).mp (first r gr obey')
    exact (index.traceUnique H hw gr gv gy tv tr) ▸ va
  refine .inr ⟨D,tests,?_⟩
  intro y gy pass ya
  have ne : w ≠ z := fun eq => zz z (eq ▸ zw)
  have free : TraceStart J s z w y := fun eq => (ne eq).elim
  obtain ⟨r,gr,run,tr⟩ := followTrace H hw zz trn gs ((read y gy).mp pass) free
  have obey' : obey w T s r False := fun i iw it =>
    run i iw ⟨fun h => (it.mp h).elim,fun eq => (ne eq).elim⟩
  exact second r gr obey' ((e' r).mpr ⟨(hX r).mpr gr,y,ya,gy,tr⟩)

def ResidualMiss (w t f p₀ p₁ : V) : Prop :=
  ∃ T, RealTests w T ∧ ∀ r, maps r w w → Passes w T r → ¬ PairHit t f p₀ p₁ r

theorem agreementOrWindowMiss (H : ZF V) (hw : omega w) (ad : AD w) (t f p₀ p₁ : V) :
    ResidualHit w t f p₀ p₁ ∨
      ∃ x k, maps x w w ∧ k ∈ w ∧ HoldsOn w x k (fun y => ¬ PairHit t f p₀ p₁ y) := by
  obtain ⟨X,hX⟩ := graphSpace H w w
  obtain ⟨U,e'⟩ := sep H X (fun y => ¬ PairHit t f p₀ p₁ y)
    (.imp (pairHitF 1 2 3 4 0) .bot) (push t (push f (push p₀ fun _ => p₁)))
    (by intro; simp only [sat,Not,pairHitS,push])
  rcases windowOrResidual H hw ad U with ⟨x,k,gx,kw,D,tests,test⟩|⟨D,tests,test⟩
  · exact .inr ⟨x,k,gx,kw,D,tests,fun y gy eq pass => ((e' y).mp (test y gy eq pass)).2⟩
  exact .inl ⟨D,tests,fun y gy pass => Classical.byContradiction fun miss =>
    test y gy pass ((e' y).mpr ⟨(hX y).mpr gy,miss⟩)⟩

theorem FixedDiagram.independentWindow (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w) (obs : RawObservations w a X O Z N₀ z₀ i₁ i₂ i₃)
    (zz : void z₁) (tr : ∀ l n r, rel L l n r → TripleRank w a z₁ r)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (cut : ComeagerCut w I z o N X R t a f j) (kj : k ∈ j)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D) (gf : fam f (cls (el X) (meet R a))) (pair' : IndependentChart w X p u v S g p₀ p₁) :
    ∃ x d, maps x w w ∧ d ∈ w ∧ HoldsOn w x d (fun y => ¬ PairHit t f p₀ p₁ y) :=
  (agreementOrWindowMiss H hw ad t f p₀ p₁).resolve_left
    (data.independentObstruction H hw ha lad tw ad obs zz tr num bank chart mask cut kj gt rt gf pair')

end IU4102.Native

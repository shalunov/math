import IU4102MatchDemand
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


theorem PatchTests.passes (H : ZF V) (hw : omega w) (prod : StreamProduct w u v)
    (schedule : PatchTests w u v D A) (gr : maps r w w) (pass : Passes w A r) :
    Passes w D r := by
  obtain ⟨x,rx⟩ := total prod.fst gr
  obtain ⟨y,ry⟩ := total prod.snd gr
  obtain ⟨b,bw,_⟩ := hw.1.1
  have identical (x : V) (gx : maps x w w) : FixedHead w x b x x := by
    obtain ⟨q,_,eq⟩ := fixedHead H gx b gx
    have fq := (eq q).mpr rfl
    refine ⟨gx,?_⟩
    intro j a
    by_cases jb : j ∈ b
    · exact (fq.head j a jb).trans (fq.2 j a)
    exact (fq.tail jb a).symm.trans (fq.2 j a)
  intro n nw
  have gx := (typed prod.fst rx).2
  have gy := (typed prod.snd ry).2
  obtain ⟨l,lw,use'⟩ := schedule n b x y nw bw gx gy
  exact use' r r (pass _ lw) ⟨x,y,x,y,rx,ry,rx,ry,identical x gx,identical y gy⟩

/-- Pull a whole output cylinder back through finite replacement. -/
theorem FixedHead.liftCylinder (H : ZF V) (gx : maps x w w)
    (patch : FixedHead w h b x y) (gt : maps t w w) (same : SameWord y t d) (bd : sub b d) :
    ∃ x', maps x' w w ∧ SameWord x x' d ∧ FixedHead w h b x' t := by
  obtain ⟨x',gx',get⟩ := fixedHead H gx b gt
  have back := (get _).mpr rfl
  refine ⟨x',gx',?_,gt,?_⟩
  · intro j v jd
    by_cases jb : j ∈ b
    · exact back.head _ _ jb
    exact (patch.tail jb v).symm.trans ((same _ _ jd).trans (back.tail jb v).symm)
  intro j v
  by_cases jb : j ∈ b
  · have ht := (patch.head j v jb).trans (same _ _ (bd _ jb))
    exact ⟨fun jv => .inl ⟨jb,ht.mpr jv⟩,fun q =>
      ht.mp ((q.resolve_right fun z => z.1 jb).2)⟩
  exact ⟨fun jv => .inr ⟨jb,(back.tail jb v).mpr jv⟩,
    fun q => (back.tail jb v).mp ((q.resolve_left fun z => jb z.1).2)⟩

theorem PatchPair.liftCylinder (H : ZF V) (prod : StreamProduct w u v)
    (patch : PatchPair w u v b h g r t) (dw : d ∈ w) (bd : sub b d)
    (gs : maps s w w) (same : SameWord t s d) :
    ∃ r', maps r' w w ∧ SameWord r r' d ∧ PatchPair w u v b h g r' s := by
  obtain ⟨x,y,l,m,rx,ry,tl,tm,fix₀,fix₁⟩ := patch
  obtain ⟨a,sa⟩ := total prod.fst gs
  obtain ⟨c,sc⟩ := total prod.snd gs
  obtain ⟨la,mc⟩ := (prod.prefixEq _ _ _ _ _ _ _ tl tm sa sc dw).mp same
  obtain ⟨x',gx',xx',ha⟩ := fix₀.liftCylinder H (typed prod.fst rx).2 (typed prod.fst sa).2 la bd
  obtain ⟨y',gy',yy',gc⟩ := fix₁.liftCylinder H (typed prod.snd ry).2 (typed prod.snd sc).2 mc bd
  obtain ⟨r',rx',ry'⟩ := prod.pair _ _ gx' gy'
  exact ⟨r',(typed prod.fst rx').1,(prod.prefixEq _ _ _ _ _ _ _ rx ry rx' ry' dw).mpr
    ⟨xx',yy'⟩,x',y',a,c,rx',ry',sa,sc,ha,gc⟩

theorem PatchPair.serve (H : ZF V) (prod : StreamProduct w u v)
    (patch : PatchPair w u v b h g r t) (bd : sub b d)
    (use' : ∀ r t, row A l r → PatchPair w u v b h g r t → row D n t)
    (hit : Served w A l r d) : Served w D n t d := by
  refine ⟨hit.1,?_⟩
  intro s gs same
  obtain ⟨r',gr',word,patch'⟩ := patch.liftCylinder H prod hit.1 bd gs same
  exact use' _ _ (hit.2 _ gr' word) patch'


end IU4102.Native

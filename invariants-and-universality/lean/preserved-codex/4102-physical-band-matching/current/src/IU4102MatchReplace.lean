import IU4102MatchCylinder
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


/-- An internal finite history carrying a witness of extendibility. -/
def MatchHistory (w b h : V) : Prop := ∃ x, maps x w w ∧ SameWord h x b

theorem MatchHistory.operator (H : ZF V) (hw : omega w) (bw : b ∈ w)
    (hist : MatchHistory w b h) :
    ∃ f, OpenParam w f ∧ ∀ x y, val f x y ↔ maps x w w ∧ FixedHead w h b x y := by
  obtain ⟨a,ga,ha⟩ := hist
  have sub : ∀ x y, FixedHead w h b x y ↔ FixedHead w a b x y := by
    intro x y
    have eq (n v : V) : n ∈ b ∧ val h n v ↔ n ∈ b ∧ val a n v :=
      ⟨fun nv => ⟨nv.1,(ha _ _ nv.1).mp nv.2⟩,fun nv => ⟨nv.1,(ha _ _ nv.1).mpr nv.2⟩⟩
    exact and_congr Iff.rfl (forall_congr' fun n => forall_congr' fun v =>
      iff_congr Iff.rfl (or_congr (eq n v) Iff.rfl))
  obtain ⟨f,gf,ev⟩ := codedGraph (A := RealStream w) (T := RealStream w) H (graphSpace H w w)
    (fun x y => FixedHead w h b x y) (fixedHeadF 2 3 4 1 0)
    (push w (push h (fun _ => b))) (by intros; simp only [fixedHeadS,push]) (by
      intro x gx
      obtain ⟨y,gy,yy⟩ := fixedHead H ga b gx
      exact ⟨y,gy,fun t => (sub x t).trans (yy t)⟩)
  refine ⟨f,⟨gf,?_,?_⟩,ev⟩
  · intro x y k xy kw
    refine ⟨k,kw,?_⟩
    intro u v uv same n t nk
    have left := ((ev _ _).mp xy).2
    have right' := ((ev _ _).mp uv).2
    by_cases nb : n ∈ b
    · exact (left.head n t nb).symm.trans (right'.head n t nb)
    exact (left.tail nb t).trans ((same n t nk).trans (right'.tail nb t).symm)
  intro x y k xy kw
  obtain ⟨d,dw,bd,kd⟩ := jointLength H hw bw kw
  refine ⟨d,dw,?_⟩
  intro v gv same
  obtain ⟨u,gu,get⟩ := fixedHead H (typed gf xy).1 b gv
  have join := (get _).mpr rfl
  have old := ((ev _ _).mp xy).2
  refine ⟨u,(ev _ _).mpr ⟨gu,gv,?_⟩,?_⟩
  · intro n t
    by_cases nb : n ∈ b
    · have hv := (old.head n t nb).trans (same n t (bd _ nb))
      exact ⟨fun nv => .inl ⟨nb,hv.mpr nv⟩,fun h' =>
        hv.mp ((h'.resolve_right fun a' => a'.1 nb).2)⟩
    exact ⟨fun nv => .inr ⟨nb,(join.tail nb t).mpr nv⟩,
      fun h' => (join.tail nb t).mp ((h'.resolve_left fun a' => nb a'.1).2)⟩
  intro n t nk
  by_cases nb : n ∈ b
  · exact join.head n t nb
  exact (old.tail nb t).symm.trans ((same n t (kd _ nk)).trans (join.tail nb t).symm)

def PatchPair (w u v b h g r t : V) : Prop :=
  ∃ x y l m, val u r x ∧ val v r y ∧ val u t l ∧ val v t m ∧
    FixedHead w h b x l ∧ FixedHead w g b y m

theorem StreamProduct.patchOperator (H : ZF V) (hw : omega w) (prod : StreamProduct w u v)
    (bw : b ∈ w) (first : MatchHistory w b h) (second : MatchHistory w b g) :
    ∃ f, OpenParam w f ∧ ∀ r t, val f r t ↔ PatchPair w u v b h g r t := by
  obtain ⟨p,op,rp⟩ := first.operator H hw bw
  obtain ⟨q,oq,rq⟩ := second.operator H hw bw
  obtain ⟨f,of',couple⟩ := prod.openCoupling H hw prod op oq
  refine ⟨f,of',?_⟩
  intro r t
  constructor
  · intro rt
    obtain ⟨x,rx⟩ := total prod.fst (typed of'.fn rt).1
    obtain ⟨y,ry⟩ := total prod.snd (typed of'.fn rt).1
    obtain ⟨l,xl⟩ := total op.fn (typed prod.fst rx).2
    obtain ⟨m,ym⟩ := total oq.fn (typed prod.snd ry).2
    obtain ⟨t',tl,tm⟩ := prod.pair l m (typed op.fn xl).2 (typed oq.fn ym).2
    cases unique of'.fn rt (couple _ _ _ _ _ _ rx ry xl ym tl tm)
    exact ⟨x,y,l,m,rx,ry,tl,tm,((rp _ _).mp xl).2,((rq _ _).mp ym).2⟩
  rintro ⟨x,y,l,m,rx,ry,tl,tm,fix₀,fix₁⟩
  exact couple _ _ _ _ _ _ rx ry ((rp _ _).mpr ⟨(typed prod.fst rx).2,fix₀⟩)
    ((rq _ _).mpr ⟨(typed prod.snd ry).2,fix₁⟩) tl tm


end IU4102.Native

import IU4102MiddleMask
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

theorem MergedRow.retains (roster : MergedRow w k c f g S)
    (mw : m ∈ w) (private' : ¬ Incident c m) : val S m x ↔ val g m x := by
  refine ⟨?_,fun mx => (roster.read m x).mpr ⟨mw,.inr ⟨private',mx⟩⟩⟩
  intro mx
  rcases ((roster.read m x).mp mx).2 with ⟨b,bm,_⟩|⟨_,gx⟩
  · exact (private' ⟨b,bm⟩).elim
  exact gx

theorem selectedRoster (H : ZF V) (gp : maps p w w) (gf : TypedRoster w k f) :
    ∃ S, TypedRoster w k S ∧ ∀ m n, val p m n → ∀ x, val S m x ↔ val f n x := by
  obtain ⟨S,gs,read⟩ := codedGraph (A := el w) (T := CellShape w k) H ⟨w,fun _ => Iff.rfl⟩
    (fun m x => ∃ n, val p m n ∧ val f n x)
    (ex (both (valF 3 2 0) (valF 4 0 1))) (push p fun _ => f)
    (by intros; simp only [exS,andS,valS,push]) (by
      intro m mw
      obtain ⟨n,mn⟩ := total gp mw
      obtain ⟨v,nv⟩ := total gf (typed gp mn).2
      refine ⟨v,(typed gf nv).2,fun u => ⟨?_,fun e' => ⟨n,mn,e'.symm ▸ nv⟩⟩⟩
      rintro ⟨l,ml,lu⟩
      exact unique gf ((unique gp ml mn) ▸ lu) nv)
  refine ⟨S,gs,?_⟩
  intro m n mn x
  refine (read m x).trans ⟨?_,fun nx => ⟨(typed gp mn).1,n,mn,nx⟩⟩
  rintro ⟨_,l,ml,lx⟩
  exact (unique gp ml mn) ▸ lx

theorem DualPattern.middleData (H : ZF V) (ka : k ∈ a)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (l : RawAddressData w a D₀) (r' : RawAddressData w a D₁) (mid : RawAddressData w a D₂) :
    ∃ S, TypedRoster w k S ∧
      (∀ m n, SharedIndex c₃ c₀ m n → ∀ x, rel D₀ k m x ↔ val S n x) ∧
      (∀ m n, SharedIndex c₄ c₁ m n → ∀ x, rel D₁ k m x ↔ val S n x) ∧
      ∀ n, n ∈ w → ¬ Incident c₀ n → ¬ Incident c₁ n → ∀ x, rel D₂ k n x ↔ val S n x := by
  obtain ⟨f,df⟩ := total l.family ka
  obtain ⟨g,dg⟩ := total r'.family ka
  obtain ⟨h,dh⟩ := total mid.family ka
  obtain ⟨s,gs,es⟩ := selectedRoster H pat.out₀.common.labels (l.roster df)
  obtain ⟨t,gt,et⟩ := selectedRoster H pat.out₁.common.labels (r'.roster dg)
  obtain ⟨T,hT⟩ := pat.parts.right.merge H gt (mid.roster dh)
  obtain ⟨S,hS⟩ := pat.parts.left.merge H gs hT.entries
  refine ⟨S,hS.entries,?_,?_,?_⟩
  · rintro m n ⟨j,jm,jn⟩ x
    exact (l.readCell df).trans ((es j m jm x).symm.trans (hS.commonRead pat.parts.left jn).symm)
  · rintro m n ⟨j,jm,jn⟩ x
    have no := pat.parts.between.reverse.excludes (show Incident c₁ n from ⟨j,jn⟩)
    exact (r'.readCell dg).trans ((et j m jm x).symm.trans
      ((hT.commonRead pat.parts.right jn).symm.trans
        (hS.retains (typed pat.parts.right.labels jn).2 no).symm))
  intro n nw no₀ no₁ x
  exact (mid.readCell dh).trans ((hT.retains nw no₁).symm.trans (hS.retains nw no₀).symm)


end IU4102.Native

import IU4102GluedBottom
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


def SameStrips (c d B T : V) : Prop :=
  ∀ l x y, l ∈ c → val B l x → val T l y → SameWord x y d

theorem BottomLine.strips (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (zz : void z₀) (za : z₀ ∈ a)
    (gf : maps f w w) (inj' : inj f) (cw : c ∈ w) (dw : d ∈ w) :
    ∃ b, b ∈ w ∧ ∀ X Y B T, RealRoster w B → RealRoster w T →
      BottomLine z₀ f X B → BottomLine z₀ f Y T → Near w I z o N b X Y →
      ∀ m l x y, l ∈ c → val f m l → val B l x → val T l y → SameWord x y d := by
  obtain ⟨u,uw,sub'⟩ := reverseBound H hw gf inj' cw
  obtain ⟨b,bw,bd⟩ := bank.coordBound H hw num z₀ dw uw
  refine ⟨b,bw,?_⟩
  intro X Y B T gb gt bx ty near m l x y lc ml lx ly n v nd
  have nw := (omegaOrd H hw).1 _ dw _ nd
  obtain ⟨q,pos⟩ := bank.position H hw num za (typed gf ml).1 nw
  have eq := near q z₀ m n x y (bd _ _ _ (sub' _ _ ml lc) nd pos) pos
    ((bx _ _ _ ml).mp lx) ((ty _ _ _ ml).mp ly)
  have gx := (typed gb lx).2
  have gy := (typed gt ly).2
  obtain ⟨r,nr⟩ := total gx nw
  obtain ⟨s,ns⟩ := total gy nw
  have same := (baseVacancy zz gx nr).symm.trans (eq.1.trans (baseVacancy zz gy ns))
  cases bitDetermined H (typed gx nr).2 (typed gy ns).2 same
  exact ⟨fun nv => unique gx nr nv ▸ ns,fun nv => unique gy ns nv ▸ nr⟩

theorem GluedChart.continuous (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (zz : void z₀) (za : z₀ ∈ a)
    (lay : BottomLayout w k c₀ c₁ f g)
    (full : OpenTypedChart w a I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁)
    (chart : GluedChart w z₀ f g V₀ V₁ p) (cw : c ∈ w) (dw : d ∈ w) :
    ∃ b, b ∈ w ∧ ∀ r s B T, val p r B → val p s T → SameWord r s b → SameStrips c d B T := by
  obtain ⟨l,lw,left⟩ := BottomLine.strips H hw num bank zz za lay.left lay.inj₀ cw dw
  obtain ⟨u,uw,right⟩ := BottomLine.strips H hw num bank zz za lay.right lay.inj₁ cw dw
  obtain ⟨b,bw,lb,ub⟩ := jointLength H hw lw uw
  refine ⟨b,bw,?_⟩
  intro r s B T rb st rs
  obtain ⟨gr,gb⟩ := typed chart.fn rb
  obtain ⟨gs,gt⟩ := typed chart.fn st
  obtain ⟨_,rx⟩ := total full.graphs.1 gr
  obtain ⟨_,ry⟩ := total full.graphs.2 gr
  obtain ⟨_,sx⟩ := total full.graphs.1 gs
  obtain ⟨_,sy⟩ := total full.graphs.2 gs
  obtain ⟨bx,by'⟩ := chart.lines _ _ _ _ rx ry rb
  obtain ⟨tx,ty⟩ := chart.lines _ _ _ _ sx sy st
  intro j x y jc jx jy
  rcases lay.covers j (typed gb jx).1 with ⟨m,mj⟩|⟨m,mj⟩
  · exact left _ _ _ _ gb gt bx tx (full.keep _ _ _ _ _ _ _ rx ry sx sy lw (rs.cut lb)).1
      _ _ _ _ jc mj jx jy
  exact right _ _ _ _ gb gt by' ty (full.keep _ _ _ _ _ _ _ rx ry sx sy uw (rs.cut ub)).2
    _ _ _ _ jc mj jx jy

#print axioms BottomLine.strips
#print axioms GluedChart.continuous
end IU4102.Native

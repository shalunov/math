import IU4102JointCylinderMask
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

def TruncateAt (w a k i j h Y Z T : V) : Prop :=
  RawAddressData w a T ∧
  (∀ m n x y, m ∈ w → n ∈ w → rel Y k m x → rel T k m y → n ∉ h → DigitAt k n x y) ∧
  (∀ m n x y, m ∈ w → n ∈ h → rel Z k m x → rel T k m y → DigitAt k n x y) ∧
  (∀ m n, m ∈ w → n ∈ w → (LinkBit Z i m n ↔ LinkBit T i m n)) ∧
  (∀ m n, m ∈ w → n ∈ w → m ∉ h → (LinkBit Y j m n ↔ LinkBit T j m n)) ∧
  (∀ m n, m ∈ h → n ∈ w → (LinkBit Z j m n ↔ LinkBit T j m n))

theorem PhysicalChart.truncate (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (hw' : h ∈ w) (ry : RawAddressData w a Y) (rz : RawAddressData w a Z) :
    ∃ T, TruncateAt w a k i j h Y Z T := by
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  have kj := by
    show k ≠ j
    intro eq
    subst j
    exact asymm H (succMem ki) (succMem ij)
  have ik : i ≠ k := by intro eq; subst k; exact noSelfMem H _ (succMem ki)
  have ji : j ≠ i := by intro eq; subst i; exact noSelfMem H _ (succMem ij)
  obtain ⟨x,xy⟩ := chart.onto H hw num bank Y ((chart.space _).mpr ry)
  obtain ⟨y,yz⟩ := chart.onto H hw num bank Z ((chart.space _).mpr rz)
  obtain ⟨S,mask⟩ := capMask H num bank k j h
  obtain ⟨t,gt,read⟩ := fixedHead H (typed chart.fn xy).1 S (typed chart.fn yz).1
  have cut := (read t).mpr rfl
  obtain ⟨T,tt⟩ := total chart.fn gt
  have rt := (chart.space _).mp (typed chart.fn tt).2
  have applyBit : ∀ r s m n v D, succ s r → m ∈ w → n ∈ w → val p v D →
      (∀ l, CellPosition w I z o N l r m n → ∀ d, val v l d ↔ val t l d) →
      (LinkBit D r m n ↔ LinkBit T r m n) := by
    intro r s m n v D sr mw nw vd same
    by_cases ra : r ∈ a
    · obtain ⟨l,pos⟩ := bank.position H hw num ra mw nw
      obtain ⟨d,ld⟩ := total gt (pos.extent bank).1
      exact (chart.bit H hw num bank sr vd pos ((same _ pos d).mpr ld)).trans
        (chart.bit H hw num bank sr tt pos ld).symm
    have rd := (chart.space _).mp (typed chart.fn vd).2
    exact iff_of_false (fun ⟨_,⟨_,rf,_⟩,_⟩ => ra (typed rd.family rf).1)
      (fun ⟨_,⟨_,rf,_⟩,_⟩ => ra (typed rt.family rf).1)
  refine ⟨T,rt,?_,?_,?_,?_,?_⟩
  · intro m n _ _ mw nw mx my nh
    obtain ⟨l,pos⟩ := bank.position H hw num ka mw nw
    exact chart.digitAt H hw num bank xy tt pos mx my
      (fun d => (cut.head _ d ((mask _ _ _ _ pos).mpr (.inl ⟨rfl,nh⟩))))
  · intro m n _ _ mw nh mx my
    obtain ⟨l,pos⟩ := bank.position H hw num ka mw ((omegaOrd H hw).1 _ hw' _ nh)
    have ns : l ∉ S := fun ls => ((mask _ _ _ _ pos).mp ls).elim
      (fun h => h.2 nh) (fun h => kj h.1)
    exact chart.digitAt H hw num bank yz tt pos mx my (fun d => (cut.tail ns d).symm)
  · intro m n mw nw
    exact applyBit _ _ _ _ _ _ ki mw nw yz (fun _ pos d =>
      (cut.tail (fun ls => ((mask _ _ _ _ pos).mp ls).elim (fun h => ik h.1)
        (fun h => ji h.1.symm)) d).symm)
  · intro m n mw nw mh
    exact applyBit _ _ _ _ _ _ ij mw nw xy (fun _ pos d =>
      (cut.head _ d ((mask _ _ _ _ pos).mpr (.inr ⟨rfl,mh⟩))))
  intro m n mh nw
  exact applyBit _ _ _ _ _ _ ij ((omegaOrd H hw).1 _ hw' _ mh) nw yz (fun _ pos d =>
    (cut.tail (fun ls => ((mask _ _ _ _ pos).mp ls).elim (fun h => kj h.1.symm)
      (fun h => h.2 mh)) d).symm)

end IU4102.Native

import IU4102LabelWiring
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


def AlignedDigits (w I z o N k h x b : V) : Prop :=
  ∀ i j, LabelWire w I z o N k h i j → ∀ d, val x i d ↔ val b j d

theorem coordinateOnto (H : ZF V) (gf : maps f w w) (if' : inj f)
    (read : ∀ x y, val p x y ↔ maps x w w ∧ ReadCoordinates w f x y)
    (gy : maps y w w) : ∃ x, maps x w w ∧ val p x y := by
  obtain ⟨x,gx,rx⟩ := restoreValue H gf if' gy gy
  refine ⟨x,gx,(read x y).mpr ⟨gx,gy,?_⟩⟩
  intro i j ij d
  refine ⟨fun id' => (rx j d).mpr ⟨(typed gf ij).2,.inl ⟨i,ij,id'⟩⟩,?_⟩
  intro jd
  rcases ((rx j d).mp jd).2 with ⟨b,bj,bd⟩|⟨no,_⟩
  · exact (if' b i j bj ij) ▸ bd
  exact (no ⟨i,ij⟩).elim

theorem wireMatching (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ad : AD w) (gh : maps h w w) (ih : inj h) (k : V)
    (ta : RealTests w A) (tb : RealTests w B) (gy : maps y w w) (dw : d ∈ w) :
    ∃ x b, maps x w w ∧ maps b w w ∧ Passes w A x ∧ Passes w B b ∧ SameWord y b d ∧
      AlignedDigits w I z o N k h x b := by
  obtain ⟨f,g,r,col⟩ := threeInjections H hw ad
  obtain ⟨q,gq,iq,wire⟩ := wireSlots H hw num bank gh ih col k
  obtain ⟨u,ou,read⟩ := coordinateProjection H hw gq iq
  obtain ⟨v,ov,read'⟩ := coordinateProjection H hw col.first col.i₀
  obtain ⟨T,tests,both'⟩ := intersectTests H hw ta tb
  obtain ⟨U,gu,run⟩ := doubleTests H hw tests ou ov
  obtain ⟨s₀,gs₀,sy⟩ := coordinateOnto H col.first col.i₀ read' gy
  obtain ⟨l,lw,ctrl⟩ := ov.continuous s₀ y d sy dw
  obtain ⟨s,gs,eq,ok⟩ := passInWord H hw ad gu gs₀ lw
  obtain ⟨x,sx⟩ := total ou.fn gs
  obtain ⟨b,sb⟩ := total ov.fn gs
  obtain ⟨px,pb⟩ := run s x b sx sb ok
  refine ⟨x,b,(typed ou.fn sx).2,(typed ov.fn sb).2,((both' x).mp px).1,((both' b).mp pb).2,ctrl s b sb eq,?_⟩
  intro i j key d
  have jw : j ∈ w := by
    obtain ⟨_,_,_,_,_,k'⟩ := key
    exact k'.1
  obtain ⟨l,jl⟩ := total col.first jw
  exact (((read s x).mp sx).2.2 i l (wire i j l key jl) d).trans
    (((read' s b).mp sb).2.2 j l jl d).symm

theorem labelMask (H : ZF V) (w I z o N k h : V) :
    ∃ S : V, ∀ j, j ∈ S ↔ j ∈ w ∧ ∃ i, LabelWire w I z o N k h i j :=
  sep H w (fun j => ∃ i, LabelWire w I z o N k h i j)
    (ex (labelWireF 2 3 4 5 6 7 8 0 1))
    (push w (push I (push z (push o (push N (push k (fun _ => h))))))) (by intro; simp only [exS,labelWireS,push])

theorem AlignedDigits.left (align : AlignedDigits w I z o N k h x b)
    (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ ∃ i, LabelWire w I z o N k h i j)
    (join : FixedHead w b S c d) : AlignedDigits w I z o N k h x d := by
  intro i j key v
  have jw : j ∈ w := by
    obtain ⟨_,_,_,_,_,k'⟩ := key
    exact k'.1
  exact (align i j key v).trans (join.head j v ((mask j).mpr ⟨jw,i,key⟩))

theorem AlignedDigits.right (num : PairNumbering w I z o)
    (align : AlignedDigits w I z o N k h₁ x c)
    (apart : ApartRows h₀ h₁)
    (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ ∃ i, LabelWire w I z o N k h₀ i j)
    (join : FixedHead w b S c d) : AlignedDigits w I z o N k h₁ x d := by
  intro i j key v
  have no : j ∉ S := by
    intro js
    obtain ⟨_,m,n,l,_,ml,jl⟩ := ((mask j).mp js).2
    obtain ⟨p,q,r,_,pr,jr⟩ := key
    have eq := (num.unique j l n r q jl.2.1 jr.2.1).1
    exact apart m p l ml (eq.symm ▸ pr)
  exact (align i j key v).trans (join.tail no v).symm

theorem AlignedDigits.keep (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (align : AlignedDigits w I z o N k h y b)
    (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (join : FixedHead w x S y r) : AlignedDigits w I z o N k h r b := by
  intro i j key v
  have no : i ∉ S := by
    obtain ⟨_,_,_,pos,_⟩ := key
    exact fun is' => noSelfMem H k ((pos.head num bank mask).mp is')
  exact (join.tail no v).trans (align i j key v)

end IU4102.Native

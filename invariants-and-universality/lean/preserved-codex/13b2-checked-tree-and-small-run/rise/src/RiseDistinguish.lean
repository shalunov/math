import RiseCompareBits
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

def Lamps (V : ZFCModel.{0}) (φ ψ θ : Formula) (o z : V.obj) :=
  ∀ Q E b a T D, Presented V Q E → V.mem b Q → (∀ p, V.mem p Q → V.atPair E p b) →
    Adapter V φ ψ o z Q E a T D → ∃ U F, Separates V θ Q E U F o a T D

theorem lamps_countable [Countable V.obj] (i : Describes Condition φ₀)
    (j : Describes SyntaxAll.Graph ψ₀) (e : Encodes θ₀ Light) :
    Lamps V φ₀ ψ₀ θ₀ V.omega V.empty := by
  rintro Q E b a T D l b₀ weak ⟨N,R,H,Y,h,k,s⟩
  obtain ⟨O,M,rfl,rfl⟩ := SyntaxAll.realize l
  obtain ⟨U,F,B,c,m,u⟩ := switchboard M b₀ i h
  refine ⟨U,F,?_⟩
  rintro p x y px py f g _ rfl
  obtain ⟨p',x₀,r⟩ := (s.1 _ _).mp px
  obtain ⟨_,y₀,r'⟩ := (s.1 _ _).mp py
  have v := (M.valid _).mp p'
  apply (spec_test s).mpr
  refine ⟨p',x₀,y₀,(interpret_iff M _ _ v).mpr ?_⟩
  apply forced_not _ _ v
  intro G t p₀
  obtain ⟨b',w,w'⟩ := selected M t (t.weaker _ p₀ _ ((M.edge _ _).mp (weak _ p'))) c
  have x₁ : t.mem (t.name x) (t.name N) :=
    (satisfaction M t (.mem 0 1) (push x (V.env N))).mpr ⟨_,p₀,r⟩
  have y₁ : t.mem (t.name y) (t.name N) :=
    (satisfaction M t (.mem 0 1) (push y (V.env N))).mpr ⟨_,p₀,r'⟩
  have eq := numbers_agree (V := extension M t) (x := t.name x) (y := t.name y) (u t b' w w') x₁ y₁ (by
    intro n n₀
    obtain ⟨d,d₀,rfl⟩ := (digit (checkInclusion M t) _).mp n₀
    exact ⟨imply_light M e m c t w w' p₀ f d₀,imply_light M e m c t w w' p₀ g d₀⟩)
  obtain ⟨A⟩ := stock_exists (extension M t)
  obtain ⟨W,bn,br⟩ := pair_pool M M t i j h k A
  rw [bn] at y₁
  apply (holds_entry (extension M t).toSets (t.name ∘ Arg V R x y)
    (extension M t).laws 0 1 2).mpr
  change (extension M t).atPair (t.name R) (t.name x) (t.name y)
  rw [br,eq]
  exact (W.edge _ _).mpr (self ((W.valid _).mp y₁))

theorem lamps (V : ZFCModel.{0}) (i : Describes Condition φ₀)
    (j : Describes SyntaxAll.Graph ψ₀) (e : Encodes θ₀ Light) :
    Lamps V φ₀ ψ₀ θ₀ V.omega V.empty := by
  let H : ZFCModel.{0} := ⟨IU11121.Hull.small V.toSets,IU11121.Hull.laws V.toSets V.laws⟩
  have c : Countable H.obj := Set.countable_range (fun i => IU11121.Hull.run V.toSets i 0)
  obtain ⟨φ,h⟩ := (show Uniform (fun M s => Lamps M φ₀ ψ₀ θ₀ (s 0) (s 1)) by
    unfold Lamps Presented
    repeat first | apply separatesF | apply adapterF | apply SyntaxAll.entryF | apply memF
                 | apply toF | apply con | apply allF | apply exF)
  let s := push H.omega (H.env H.empty)
  exact (h V (fun i => (s i).val)).mp
    ((IU11121.Hull.holds V.toSets φ s).mp ((h H s).mpr (lamps_countable i j e)))

end IU13B2.Dyadic.InternalTree.Rise

import IU13BPriorBounds

namespace IU13B1.Prior
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


def Applicable (V : ZFCModel.{0}) (L p H F U k w : V.obj) :=
  ∃ x y n t b, t = V.ordered x y ∧ k = V.ordered t n ∧ V.atPair U n b ∧ Assured V L p H F x y b w

theorem applicableF (L p H F U k w : Nat) :
    Uniform (fun V s => Applicable V (s L) (s p) (s H) (s F) (s U) (s k) (s w)) := by
  unfold Applicable
  repeat first | apply assuredF | apply SyntaxAll.entryF | apply SyntaxAll.pairF | apply con | apply exF

theorem assign (M : Presentation Ω) (g : Generic Ω G) (hp : p ∈ G)
    (bound : ∀ x y n, ∃ w, V.mem w X ∧ Assured V M.edges p H F x y n w) :
    ∃ h, Functional V h ∧ ∀ x y n, V.mem x X → V.mem y X → V.mem n V.omega →
      ∃ w, V.mem w X ∧ V.atPair h (V.ordered (V.ordered x y) n) w ∧
        ∀ z, Sole (extension M g) (g.name H) (g.name F) (g.name x) (g.name y)
          ((checkInclusion M g).j n) z → z = g.name w := by
  obtain ⟨A,U,_,k⟩ := check_map M V.omega V.empty
  obtain ⟨B,t⟩ := V.cartesian X X
  obtain ⟨K,u⟩ := V.cartesian B V.omega
  obtain ⟨φ',d'⟩ := applicableF 5 6 7 8 9 0 1
  obtain ⟨R,r⟩ := V.relate K X (push M.edges (push p (push H (push F (V.env U)))))
    (fun s => Applicable V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1)) ⟨φ',d' V⟩
  change V.Rel K X R (Applicable V M.edges p H F U) at r
  obtain ⟨h,m,q⟩ := select r (by
    intro b j
    obtain ⟨l,n,j₀,jn,rfl⟩ := (u _).mp j
    obtain ⟨x,y,_,_,rfl⟩ := (t _).mp j₀
    obtain ⟨w,z,a⟩ := bound x y (V.app U n)
    exact ⟨w,z,x,y,n,_,_,rfl,rfl,(k.graph.2 n jn).2,a⟩)
  refine ⟨h,⟨_,_,m⟩,?_⟩
  intro x y n i j l
  have c := (product_entry u _ _).mpr ⟨(product_entry t _ _).mpr ⟨i,j⟩,l⟩
  obtain ⟨x',y',n',b',v,rfl,d,e,o⟩ := q _ c
  obtain ⟨a,rfl⟩ := ordered_inj (M := V) d
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) a
  obtain ⟨w,z⟩ := m.2 _ c
  refine ⟨_,w,z,?_⟩
  change ∀ z, Sole (extension M g) (g.name H) (g.name F) (g.name x) (g.name y) (check M g n) z → _
  rw [check_eq M g (k.label _ _ e)]
  exact o.value M g hp

end IU13B1.Prior

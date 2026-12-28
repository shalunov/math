import RiseMixPair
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

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

variable {A' : Stock V} {B' : V.Map f (C V) (C V)}


def GivenRow (V : ZFCModel.{0}) (T D p q a v : V.obj) :=
  ∃ b, Bank13B2.Prefix V q a b ∧ Both V T D a p q b v

def JointGraph (V : ZFCModel.{0}) (T D p q r : V.obj) :=
  graphCS V r ∧ (∀ a, support V r a ↔ support V p a ∨ support V q a) ∧
    ∀ a v, V.atPair r a v → GivenRow V T D p q a v

theorem joint_graph (sys : System V P L T D₀ φ₀ ψ₀)
    (p₀ : V.mem p P) (q₀ : V.mem q P) (u : CompatibleCuts V P L p q) :
    ∃ r, JointGraph V T D₀ p q r := by
  obtain ⟨X,hX,sX,zX⟩ := sys.iter.supports _ p₀
  obtain ⟨Y,hY,sY,zY⟩ := sys.iter.supports _ q₀
  obtain ⟨A,hA,m⟩ := count_union hX hY
  have sA : V.sub A V.omegaTwo := fun x h => ((m x).mp h).elim (sX x) (sY x)
  have d (x) : V.mem x A ↔ support V p x ∨ support V q x := by rw [m,zX,zY]
  obtain ⟨_,g⟩ := V.relate A (Choices V T) (push T (push D₀ (push p (V.env q))))
    (fun s => GivenRow V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1)) (by
      unfold GivenRow Bank13B2.Prefix
      repeat first | apply dBoth | apply D.atom | apply D.orderedEq
                   | apply D.iff | apply D.every | apply D.both | apply D.some)
  change V.Rel A (Choices V T) _ (GivenRow V T D₀ p q) at g
  obtain ⟨r,l,y⟩ := select g (by
    intro a h
    obtain ⟨b,pr⟩ := prefix_exists V q a
    obtain ⟨w,z⟩ := mix_pair sys p₀ q₀ u (sA _ h) ((d _).mp h) pr
    exact ⟨_,choice_bound z.1,b,pr,z⟩)
  have e (x) : support V r x ↔ V.mem x A :=
    ⟨by rintro ⟨_,z⟩; exact (pair_domain l z).1,fun h => ⟨_,(l.2 _ h).2⟩⟩
  refine ⟨r,⟨?_,fun _ _ _ b c => (map_at l b).symm.trans (map_at l c),
    A,sA,hA,fun _ h => (e _).mp h⟩,fun _ => (e _).trans (d _),?_⟩
  · intro t h
    obtain ⟨x,_,rfl⟩ := l.1 _ h
    exact ⟨x,_,rfl⟩
  intro a v k
  rw [←map_at l k]
  exact y _ (pair_domain l k).1

end IU13B2.Dyadic.InternalTree.Rise

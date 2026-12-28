import RiseStageList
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

def OldBy {V : ZFCModel.{0}} {G : Set V.obj} {O : IU11121.Forcing.Order V.toSets}
    (M : Presentation O) (g : Generic O G) (Y R a : V.obj) (x : (extension M g).obj) :=
  let E := extension M g
  let v := checkInclusion M g
  Appeared E (v.j (V.power Y)) (v.j R) (filterObj M g) E.omega (v.j a) x

theorem earlier (sys : System V P L T D₀ φ₀ ψ₀)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (r : CutsAt V P R) (t : V.Product V.omega P Y)
    (a₀ : V.mem a V.omegaTwo) (cf : V.Cofinality V.omegaOne a) (c : Cut V P a Q)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (h : Generic (internalOrder (cut_order sys.iter.orderOn c)) (segment V G Q))
    (j : Inclusion (extension N h) (extension M g))
    (k : ∀ z, j.j ((checkInclusion N h).j z) = (checkInclusion M g).j z)
    {x : (extension N h).obj} (x₀ : (extension N h).mem x (C (extension N h))) :
    ∃ b, V.mem b a ∧ ∀ d, V.mem d a → V.sub b d → OldBy M g Y R d (j.j x) := by
  obtain ⟨b,U,i,l,h',y,_,u⟩ := continuous_reals sys a₀ cf c N h x x₀
  let N' := Cross.graph (cut_order sys.iter.orderOn l)
  obtain ⟨v,e,_⟩ := segment_inclusion N h N' h'
  obtain ⟨τ,m⟩ := as_name h' y
  obtain ⟨Z,z⟩ := Cross.digits N' V.omega τ
  have row (n p) (q : V.atPair Z n p) : V.mem n V.omega ∧ V.mem p U := by
    obtain ⟨_,_,m,h,b⟩ := z.1 _ q
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) b
    exact ⟨m,(N'.valid _).mp h⟩
  have w : V.mem Z (V.power Y) := by
    apply (V.laws.power_spec _ _).mpr
    intro q d
    obtain ⟨_,_,f,b,rfl⟩ := z.1 _ d
    exact (t _).mpr ⟨_,_,f,((l _).mp ((N'.valid _).mp b)).1,rfl⟩
  refine ⟨b,i,?_⟩
  intro d d₀ s
  obtain ⟨S,q⟩ := cut_exists V P d
  have w' : Visible (checkInclusion M g) (filterObj M g) G := filter_mem M g
  apply (at_stage r (V.laws.omegaTwo_spec.1.1.1 _ a₀ _ d₀) q w' (fun p m => g.valid p m) _).mpr
  refine ⟨old_real j x₀,Z,w,?_⟩
  intro n n₀
  have read : Bank13B2.read V (segment V (segment V G Q) U) Z n ↔
      Bank13B2.read V (segment V G S) Z n := by
    constructor
    · rintro ⟨p,⟨⟨g',_⟩,u'⟩,b'⟩
      exact ⟨p,⟨g',cut_inside l q s _ u'⟩,b'⟩
    rintro ⟨p,⟨g',_⟩,b'⟩
    have f := (row _ _ b').2
    exact ⟨p,⟨⟨g',cut_inside l c ((ord_mem V.laws.omegaTwo_spec.1.1 a₀).1 _ i) _ f⟩,f⟩,b'⟩
  apply Iff.trans _ ((digit_mem N' z h' n₀).trans read)
  have a := u v e
  rw [←k,←a,←e]
  exact (j.mem _ _).trans ((v.mem _ _).trans (by rw [m]; rfl))

end IU13B2.Dyadic.InternalTree.Rise

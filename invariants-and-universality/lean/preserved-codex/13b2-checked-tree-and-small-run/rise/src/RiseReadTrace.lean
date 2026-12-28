import RiseBefore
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

theorem master_equiv [Countable V.obj] (M : Presentation O) (i : O.valid q)
    (w : Setup M H A U f a b π τ d r v X Y Z forms) :
    Reading.Master V M.carrier M.edges A q ↔
      ∀ {G}, Generic O G → q ∈ G → Pass V π d r X Y (Stream V b G) := by
  refine ⟨fun u _ g h => (w.master_test u g h).1,?_⟩
  intro k
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,pr,_,_,_,z⟩ := missed M i no
  obtain ⟨G,g,e⟩ := generate O pr.1
  exact (z g e).2 ((true_test w.read w.masks w.old w.tests g).mp (k g (z g e).1))

def OnTrace (V : ZFCModel.{0}) (π d r X Y n : V.obj) (I : Set V.obj) :=
  n ∈ I ∧ Pass V π d r X Y I

theorem trace_read {M : Presentation O} (w : Setup M H A U f a b π τ d r v X Y Z forms)
    (m : V.mem n V.omega) (e : V.app b n = p) (g : Generic O G) :
    let E := extension M g
    let j := checkInclusion M g
    ∃ t y, E.mem t (C E) ∧ E.mem y (C E) ∧ Transport j (Stream V b G) (SetOf E t) ∧
      (∀ i, E.mem i E.omega → (E.mem i y ↔ Scan E (j.j π) (j.j v) (SetOf E t) i)) ∧
      (OnTrace E (j.j π) (j.j d) (j.j r) (j.j X) (j.j Y) (j.j n) (SetOf E t) ↔
        p ∈ G ∧ Hits V M.carrier M.edges A G) ∧
      (OnTrace E (j.j π) (j.j d) (j.j r) (j.j X) (j.j Y) (j.j n) (SetOf E t) →
        E.mem (g.name τ) (C E) → g.name τ = y) := by
  intro E j
  obtain ⟨t,h,k⟩ := real_stream (M := M) g w.read.domain
  obtain ⟨y,u,z⟩ := scan_real E (j.j π) (j.j v) t
  have i : j.j n ∈ SetOf E t ↔ p ∈ G := by
    rw [k.2]
    constructor
    · rintro ⟨l,a',q⟩
      obtain rfl := j.inj _ _ q
      exact e ▸ a'.2
    exact fun a' => ⟨n,⟨m,e.symm ▸ a'⟩,rfl⟩
  have b' : OnTrace E (j.j π) (j.j d) (j.j r) (j.j X) (j.j Y) (j.j n) (SetOf E t) ↔
      p ∈ G ∧ Hits V M.carrier M.edges A G := and_congr i
    (k.pass.trans (true_test w.read w.masks w.old w.tests g))
  refine ⟨_,_,h,u,k,z,b',?_⟩
  intro p₀ p₁
  have a₀ := w.read.digit g ((w.read.test G).mpr (b'.mp p₀).2)
  apply E.laws.ext
  intro a'
  by_cases l : E.mem a' E.omega
  · obtain ⟨i',w',rfl⟩ := (digit j _).mp l
    exact (a₀ _ w').trans ((k.scan _).symm.trans (z _ l).symm)
  exact iff_of_false (fun f => l ((E.laws.power_spec _ _).mp p₁ _ f))
    (fun f => l ((E.laws.power_spec _ _).mp u _ f))

end IU13B2.Dyadic.InternalTree.Rise

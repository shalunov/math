import TreeAbsoluteFilter
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension Cross StemCode
namespace Reading
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}
variable {π τ ρ₀ δ₀ γ₀ : V.obj}

variable {Z : V.obj} {forms : List Formula} {M : Presentation O}

theorem real_stream (g : Generic O G) (m : V.Map b V.omega A) :
    let e := checkInclusion M g
    ∃ t, (extension M g).mem t (C (extension M g)) ∧
      Transport e (Stream V b G) (SetOf (extension M g) t) := by
  intro e
  obtain ⟨t,h,k⟩ := stream_real M g m
  refine ⟨t,h,fun _ m => m.1,?_⟩
  intro j
  constructor
  · intro u
    obtain ⟨i,d,rfl⟩ := (digit e _).mp (((extension M g).laws.power_spec _ _).mp h _ u)
    exact ⟨_,(k _ d).mp u,rfl⟩
  rintro ⟨i,d,rfl⟩
  exact (k _ d.1).mpr d

theorem Setup.readback (w : Setup M H A U f a b π τ d r v X Y Z forms)
    (g : Generic O G) (l : ∀ p ∈ G, ∀ q, Short V a p q → q ∈ G) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ t u y, E.mem t (C E) ∧ E.mem u (C E) ∧ E.mem y (C E) ∧
      Transport e (Stream V b G) (SetOf E t) ∧
      SetOf E u = Shorter E (e.j π) (e.j X) (e.j Z) (SetOf E t) ∧
      (∀ i, E.mem i E.omega → (E.mem i y ↔ Scan E (e.j π) (e.j v) (SetOf E u) i)) ∧
      (Pass E (e.j π) (e.j d) (e.j r) (e.j X) (e.j Y) (SetOf E t) ↔
        Hits V M.carrier M.edges A G) ∧
      (Pass E (e.j π) (e.j d) (e.j r) (e.j X) (e.j Y) (SetOf E u) ↔
        LocalFilter V M.carrier M.edges A (Listed V A M.carrier a G)) ∧
      (Pass E (e.j π) (e.j d) (e.j r) (e.j X) (e.j Y) (SetOf E u) →
        Hits V M.carrier M.edges A G → t = u ∧ (E.mem (g.name τ) (C E) → g.name τ = y)) := by
  intro E e
  obtain ⟨t,h,k⟩ := real_stream (M := M) g w.read.domain
  obtain ⟨u,j,c⟩ := shorten_real E (e.j π) (e.j X) (e.j Z) t
  obtain ⟨y,n,m⟩ := scan_real E (e.j π) (e.j v) u
  have s : Transport e (Shorter V π X Z (Stream V b G)) (SetOf E u) := by
    rw [c]
    exact k.shorts
  obtain ⟨i,b₀,f⟩ := w.check g l
  refine ⟨_,_,_,h,j,n,k,c,m,k.pass.trans i,s.pass.trans b₀,?_⟩
  intro p q
  obtain ⟨a,d'⟩ := f (s.pass.mp p)
  constructor
  · apply E.laws.ext
    intro z
    exact (k.2 z).trans ((by rw [←a.mp q] : (∃ i ∈ Stream V b G, e.j i = z) ↔
      ∃ i ∈ Shorter V π X Z (Stream V b G), e.j i = z).trans (s.2 z).symm)
  intro z
  apply E.laws.ext
  intro i
  by_cases r₀ : E.mem i E.omega
  · obtain ⟨j,w,rfl⟩ := (digit e _).mp r₀
    exact (d' q _ w).trans ((s.scan _).symm.trans (m _ r₀).symm)
  exact iff_of_false (fun t => r₀ ((E.laws.power_spec _ _).mp z _ t))
    (fun t => r₀ ((E.laws.power_spec _ _).mp n _ t))
end Reading

end IU13B2.Dyadic.InternalTree

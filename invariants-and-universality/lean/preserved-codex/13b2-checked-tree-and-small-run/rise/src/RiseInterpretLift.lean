import RiseDenseSegment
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


theorem interpret_lift (e : Inclusion V W') (F x : V.obj) :
    e.j (interpret V F x) = interpret W' (e.j F) (e.j x) := by
  obtain ⟨T,t,m⟩ := ground_transitive_cover V x
  obtain ⟨R,g,d⟩ := Read.evaluate t F
  have v (y) (a : V.mem y T) :
      W'.app (e.j g) (e.j y) = e.j (V.app g y) :=
    map_at (lift_map e d.map) ((e.graph _ _ _).mpr (d.map.2 _ a).2)
  have l : Read.Evaluation W' (e.j T) (e.j F) (e.j R) (e.j g) := by
    refine ⟨trans_image e t,lift_map e d.map,?_⟩
    intro y a z
    obtain ⟨b,i,rfl⟩ := (e.members _ _).mp a
    rw [v b i,e.members]
    constructor
    · rintro ⟨w,h,rfl⟩
      obtain ⟨c,⟨p,k,q⟩,rfl⟩ := (d.rule _ i _).mp h
      exact ⟨_,⟨_,(e.mem _ _).mpr k,(e.graph _ _ _).mpr q⟩,v _ (Read.stays t i ⟨p,k,q⟩)⟩
    rintro ⟨c,⟨p,k,q⟩,rfl⟩
    obtain ⟨w,n,rfl⟩ := (e.members _ _).mp (Read.stays (trans_image e t) a ⟨p,k,q⟩)
    obtain ⟨r,u,rfl⟩ := (e.members _ _).mp k
    exact ⟨_,(d.rule _ i _).mpr ⟨w,⟨_,u,(e.graph _ _ _).mp q⟩,rfl⟩,(v w n).symm⟩
  rw [interpret,interpret,←(interprets _ _ _).choose_spec _ _ _ d m,
    ←(interprets _ _ _).choose_spec _ _ _ l ((e.mem _ _).mpr m),v _ m]

theorem interpret_name (M : Presentation O) (g : Generic O G) (x : V.obj) :
    interpret (extension M g) (filterObj M g) ((checkInclusion M g).j x) = g.name x := by
  let E := extension M g
  let j := checkInclusion M g
  obtain ⟨T,t,m⟩ := ground_transitive_cover V x
  obtain ⟨f,R,l,u⟩ := evaluation_map M g T
  change E.Map f (j.j T) R at l
  change ∀ y, V.mem y T → E.app f (j.j y) = g.name y at u
  have w : Visible j (filterObj M g) G := filter_mem M g
  have d : Read.Evaluation E (j.j T) (filterObj M g) R f := by
    refine ⟨trans_image j t,l,?_⟩
    intro y k z
    obtain ⟨b,i,rfl⟩ := (j.members _ _).mp k
    rw [u b i]
    constructor
    · intro e
      obtain ⟨c,p,h,q,rfl⟩ := (g.members _ _).mp e
      exact ⟨_,(live_image w _ _).mpr ⟨c,⟨p,h,q⟩,rfl⟩,
        u c ((j.mem _ _).mp (Read.stays (trans_image j t) k
          ((live_image w _ _).mpr ⟨c,⟨p,h,q⟩,rfl⟩)))⟩
    rintro ⟨c,e,rfl⟩
    obtain ⟨a,⟨p,h,q⟩,rfl⟩ := (live_image w _ _).mp e
    rw [u _ ((j.mem _ _).mp (Read.stays (trans_image j t) k e))]
    exact (g.members _ _).mpr ⟨a,p,h,q,rfl⟩
  exact ((interprets _ _ _).choose_spec _ _ _ d ((j.mem _ _).mpr m)).symm.trans (u _ m)

end IU13B2.Dyadic.InternalTree.Rise

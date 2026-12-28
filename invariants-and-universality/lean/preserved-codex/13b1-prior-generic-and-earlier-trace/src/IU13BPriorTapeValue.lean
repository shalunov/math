import IU13BPriorTape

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


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj} {env : Env V}
variable {α : Property}

theorem tape_value {N : ZFCModel.{0}} {e : Inclusion V N} {I : N.obj}
    (w : Tape V P V.omega K σ) (u : ∀ p ∈ G, V.mem p P) (v : Visible e I G) (y : N.obj) :
    N.mem y (interpret N I (e.j σ)) ↔
      ∃ n, V.mem n V.omega ∧ e.j n = y ∧ Bank13B2.read V G K n := by
  rw [Rise.interpret_iff]
  constructor
  · rintro ⟨t,a,rfl⟩
    obtain ⟨x,⟨p,m,l⟩,rfl⟩ := (live_image v _ _).mp a
    obtain ⟨n,b,c,d⟩ := w.1 _ _ l
    exact ⟨_,b,(Sparse.label v m (u _ m) c).symm,p,m,d⟩
  rintro ⟨n,b,rfl,p,m,l⟩
  obtain ⟨x,c,d⟩ := w.2 _ _ l b (u _ m)
  exact ⟨_,(live_image v _ _).mpr ⟨x,⟨p,m,d⟩,rfl⟩,Sparse.label v m (u _ m) c⟩

theorem tape_eq (M : Presentation Ω) (w : Tape V M.carrier V.omega K σ)
    (z : Spells M K τ) (g : Generic Ω G) : g.name σ = g.name τ := by
  let e := checkInclusion M g
  let N := extension M g
  have u := (to_meets M g).inside
  apply N.laws.ext
  intro y
  have a := tape_value (e := checkInclusion M g) (I := filterObj M g) w u (filter_mem M g) y
  rw [interpret_name M g] at a
  refine a.trans ⟨?_,?_⟩
  · rintro ⟨n,i,rfl,d⟩
    exact ((z g).2 _ i).mpr d
  intro m
  obtain ⟨n,i,rfl⟩ := (Reading.digit e _).mp ((N.laws.power_spec _ _).mp (z g).1 _ m)
  exact ⟨_,i,rfl,((z g).2 _ i).mp m⟩

end IU13B1.Prior

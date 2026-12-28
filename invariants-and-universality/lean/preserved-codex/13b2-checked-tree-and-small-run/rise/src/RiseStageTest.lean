import RiseEarlyTables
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

def CutsAt (V : ZFCModel.{0}) (P R : V.obj) :=
  V.Rel V.omegaTwo P R (fun x p => early V p x)

theorem cuts_at (V : ZFCModel.{0}) (P : V.obj) : ∃ R, CutsAt V P R :=
  V.relate V.omegaTwo P (V.env P) (fun s => early V (s 1) (s 0)) (by unfold early support; int16410)

def Appeared (V : ZFCModel.{0}) (Y R H o a x : V.obj) :=
  V.sub x o ∧ ∃ U, V.mem U Y ∧ ∀ n, V.mem n o →
    (V.mem n x ↔ ∃ p, V.mem p H ∧ V.atPair R a p ∧ V.atPair U n p)

theorem at_stage {Y : V.obj} (r : CutsAt V P R) (a₀ : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (w : Visible e F' G) (p : ∀ t ∈ G, V.mem t P) (x : W'.obj) :
    Appeared W' (e.j (V.power Y)) (e.j R) F' W'.omega (e.j a) x ↔ W'.mem x (C W') ∧
      ∃ U, V.mem U (V.power Y) ∧ ∀ i, V.mem i V.omega →
        (W'.mem (e.j i) x ↔ Bank13B2.read V (segment V G Q) U i) := by
  unfold Appeared
  rw [show W'.mem x (C W') ↔ W'.sub x W'.omega from W'.laws.power_spec _ _]
  apply and_congr_right
  intro _
  have test (U i : V.obj) :
      (∃ t, W'.mem t F' ∧ W'.atPair (e.j R) (e.j a) t ∧ W'.atPair (e.j U) (e.j i) t) ↔
        Bank13B2.read V (segment V G Q) U i := by
    constructor
    · rintro ⟨t,u,b,h⟩
      obtain ⟨z,m,rfl⟩ := (w _).mp u
      exact ⟨z,⟨m,(c _).mpr ⟨p _ m,(r.2 _ _ a₀ (p _ m)).mp ((e.graph _ _ _).mp b)⟩⟩,
        (e.graph _ _ _).mp h⟩
    rintro ⟨t,⟨m,u⟩,b⟩
    exact ⟨_,(w _).mpr ⟨_,m,rfl⟩,(e.graph _ _ _).mpr ((r.2 _ _ a₀ (p _ m)).mpr ((c _).mp u).2),
      (e.graph _ _ _).mpr b⟩
  constructor
  · rintro ⟨u,k,s⟩
    obtain ⟨U,v,rfl⟩ := (e.members _ _).mp k
    exact ⟨U,v,fun i m => (s _ ((digit e _).mpr ⟨_,m,rfl⟩)).trans (test U i)⟩
  rintro ⟨U,v,s⟩
  refine ⟨_,(e.mem _ _).mpr v,?_⟩
  intro z i
  obtain ⟨n,m,rfl⟩ := (digit e _).mp i
  exact (s n m).trans (test U n).symm

theorem small_real (M : Presentation O) (g : Generic O G) (U : V.obj) :
    let E := extension M g
    let u := checkInclusion M g
    ∃ y, E.mem y (C E) ∧ ∀ i, V.mem i V.omega →
      (E.mem (u.j i) y ↔ Bank13B2.read V G U i) := by
  intro E u
  obtain ⟨y,b⟩ := E.cut E.omega (push (filterObj M g) (E.env (u.j U)))
    (fun s => ∃ p, E.mem p (s 1) ∧ E.atPair (s 2) (s 0) p) (by int16410)
  refine ⟨y,(E.laws.power_spec _ _).mpr (fun _ h => ((b _).mp h).1),?_⟩
  intro i m
  apply (b _).trans
  constructor
  · rintro ⟨_,_,a,h⟩
    obtain ⟨p,k,rfl⟩ := (filter_mem M g _).mp a
    exact ⟨p,k,(u.graph _ _ _).mp h⟩
  rintro ⟨p,k,h⟩
  exact ⟨(digit u _).mpr ⟨_,m,rfl⟩,_,(filter_mem M g _).mpr ⟨_,k,rfl⟩,(u.graph _ _ _).mpr h⟩

end IU13B2.Dyadic.InternalTree.Rise

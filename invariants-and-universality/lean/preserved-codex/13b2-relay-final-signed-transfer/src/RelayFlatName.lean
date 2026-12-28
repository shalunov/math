import RelayDigitGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def flatDigits (V : ZFCModel.{0}) (Y Z α : V.obj) :=
  (∀ x, V.mem x α → ∃ i t u, V.mem i V.omega ∧ V.mem t Y ∧ V.atPair Z i t ∧
    Checked V Y i u ∧ x = V.ordered u t) ∧
    ∀ i t, V.mem i V.omega → V.mem t Y → V.atPair Z i t →
      ∃ u, Checked V Y i u ∧ V.atPair α u t

theorem flat_name (V : ZFCModel.{0}) (Y Z : V.obj) : ∃ α, flatDigits V Y Z α := by
  obtain ⟨T,h,l⟩ := IU11121.Extension.family (x := V.omega) (fun x _ => labels_total V Y x)
  obtain ⟨α,r⟩ := V.relate (V.sUnion (V.sUnion T)) Y (push V.omega (push Z (V.env T)))
    (fun s => ∃ i, V.mem i (s 2) ∧ V.atPair (s 3) i (s 1) ∧ V.atPair (s 4) i (s 0)) (by int16410)
  refine ⟨α,?_,?_⟩
  · intro x j
    obtain ⟨u,t,m,n,rfl⟩ := r.1 _ j
    obtain ⟨i,a,b,c⟩ := (r.2 _ _ m n).mp j
    exact ⟨_,_,_,a,n,b,⟨T,h,c⟩,rfl⟩
  intro i t m n k
  obtain ⟨_,u⟩ := l _ m
  exact ⟨_,⟨T,h,u⟩,(r.2 _ _ (IU11121.Extension.second_bound u) n).mpr ⟨_,m,k,u⟩⟩

theorem flatDigits.match_real (d : flatDigits V M.carrier Z α)
    (g : Generic O I) {t : (extension M g).obj} (u : (extension M g).mem t (C (extension M g)))
    (k : ∀ i, V.mem i V.omega → (i ∈ projectedHit V Z I ↔
      (extension M g).mem ((checkInclusion M g).j i) t)) : g.name α = t := by
  let e := checkInclusion M g
  let E := extension M g
  apply E.laws.ext
  intro x
  refine (g.members _ _).trans ?_
  constructor
  · rintro ⟨_,_,m,j,rfl⟩
    obtain ⟨_,_,_,n,_,a,b,eq⟩ := d.1 _ j
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    rw [← check_eq M g b]
    exact (k _ n).mp ⟨_,m,a⟩
  intro h
  have x₀ : E.mem x (e.j V.omega) := by
    rw [e.natural]
    exact (E.laws.power_spec _ _).mp u _ h
  obtain ⟨i,i₀,rfl⟩ := (e.members _ _).mp x₀
  obtain ⟨_,l,j⟩ := (k _ i₀).mpr h
  obtain ⟨_,m,n⟩ := d.2 _ _ i₀ ((M.valid _).mpr (g.valid _ l)) j
  exact ⟨_,_,l,n,(check_eq M g m).symm⟩

end IU13B2.Dyadic.InternalTree.Loom

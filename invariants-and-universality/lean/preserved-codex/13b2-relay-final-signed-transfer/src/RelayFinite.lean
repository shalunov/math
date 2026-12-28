import RelayRun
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

theorem finite_inside (h : FirstTrace.Fragment V U) (a : V.sub A U)
    (n : FiniteSet V A) : V.mem A U :=
  closed_finite h.empty (fun _ _ b c => h.merge b (h.pair c c)) a n

theorem finite_graph_inside (h : FirstTrace.Fragment V U) (a : V.mem A U)
    (n : FiniteSet V A) (g : V.Map u A B) (b : V.mem B U) : V.mem u U := by
  apply finite_inside h
  · intro z j
    obtain ⟨i,k,rfl⟩ := g.1 _ j
    exact h.ordered (h.transitive _ a _ k) (h.transitive _ b _ (g.2 i k).1)
  obtain ⟨m,hm,k⟩ := n
  obtain ⟨R,d⟩ := V.relate u A (V.env A)
    (fun z => ∃ y, z 0 = V.ordered (z 1) y) (by int16410)
  change V.Rel u A R (fun x y => ∃ z, x = V.ordered y z) at d
  apply finite_of_le (ZFCModel.trans (disjoint_codes d ?_ ?_) (small_of_equinum k)) hm
  · intro x p
    obtain ⟨_,q,l⟩ := g.1 _ p
    exact ⟨_,q,_,l⟩
  rintro _ _ i b c _ ⟨y,rfl⟩ ⟨z,rfl⟩
  exact congrArg (V.ordered i) ((map_at g (x := i) (y := y) b).symm.trans (map_at g c))

def insideFinite (V : ZFCModel.{0}) (H o x : V.obj) :=
  ∃ n, V.mem n o ∧ ∃ f, V.mem f H ∧ V.Map f x n ∧ V.InjOn f x

theorem ciFinite (o x : Nat) :
    codesIn (fun V H r => insideFinite V H (r o) (r x)) :=
  ciBex o (ciSome (ciInjection 0 (x+2) 1))

theorem inside_finite (h : FirstTrace.Fragment V U) (a : V.mem A U) :
    insideFinite V U V.omega A ↔ FiniteSet V A := by
  constructor
  · rintro ⟨n,i,f,_,m⟩
    exact finite_of_le ⟨f,m⟩ i
  intro z
  obtain ⟨n,i,f,m,j,_⟩ := z
  have q : FiniteSet V A := finite_of_le ⟨f,m,j⟩ i
  exact ⟨_,i,_,finite_graph_inside h a q m (h.transitive _ h.omega _ i),m,j⟩

end IU13B2.Dyadic.InternalTree.Loom

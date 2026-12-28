import RelayTriples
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

theorem TripleDomain.small (u : TripleDomain V U P Q T L)
    (a : V.mem (V.ordered p x) T) : V.mem p P ∧ V.mem x Q ∧ Covered V p x := by
  obtain ⟨_,j,_,i,d,e⟩ := (u.points _).mp a
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) d
  exact ⟨j,i,e⟩

theorem TripleDomain.big (u : TripleDomain V U P Q T L) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (a : V.mem z T) : Triple W z := by
  obtain ⟨_,i,_,j,rfl,k⟩ := (u.points _).mp a
  obtain ⟨_,_,_,rfl⟩ := split_stock W ((w _).mp j).2
  exact triple_simple.mpr ⟨r.ok i,((w _).mp j).2,_,_,rfl,k _ _ rfl⟩

theorem TripleDomain.step (u : TripleDomain V U P Q T L) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (a : V.mem z T) (b : V.mem y T) :
    V.atPair L z y ↔ IU11121.Forcing.Refines (tripleOrder W) z y :=
  (u.edges.2 _ _ a b).trans ⟨fun k => ⟨u.big r w a,u.big r w b,k⟩,fun k => k.2.2⟩

theorem TripleDomain.build (u : TripleDomain V U P Q T L) (i : V.mem a P)
    (j : V.mem (V.ordered s J) Q) (n : ∀ x, V.mem x J → Has V a x) :
    V.mem (V.ordered a (V.ordered s J)) T := by
  refine (u.points _).mpr ⟨_,i,_,j,rfl,?_⟩
  intro _ _ e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact n

theorem TripleDomain.reach (u : TripleDomain V U P Q T L)
    (r : FirstTrace.Roster V U X P) (w : Portion V U W.Q Q)
    (d : V.mem D U) (n : DenseOn V T L D) (j : V.mem x Q) (g : FilterOver V U P F) :
    ∃ a y, V.mem a F ∧ V.mem y Q ∧ V.atPair D a y ∧
      Edge V V.omega (C V) a (V.ordered y x) := by
  obtain ⟨B,b,l⟩ := u.tests _ _ d j
  have h : DenseIn V P B := by
    refine ⟨fun _ m => ((l _).mp m).1,?_⟩
    intro p i
    obtain ⟨_,_,_,rfl⟩ := split_stock W ((w _).mp j).2
    obtain ⟨s,f⟩ := hands_inside r w j
    obtain ⟨a,k,v,t⟩ := cover_hand r i s f
    have m := u.build k j t
    obtain ⟨_,y,c⟩ := n.2 _ m
    obtain ⟨_,e,_,_,rfl,_⟩ := (u.points _).mp (n.1 _ y)
    have q := ((step_simple _ _ _ _ _).mp ((u.edges.2 _ _ (n.1 _ y) m).mp c)).1
    exact ⟨_,(l _).mpr ⟨e,_,y,_,m,c,⟨_,rfl⟩,_,rfl⟩,down v q⟩
  obtain ⟨_,i,t⟩ := g.meets _ b h
  obtain ⟨_,_,s,_,m,e,⟨_,rfl⟩,_,rfl⟩ := (l _).mp t
  exact ⟨_,_,i,(u.small (n.1 _ s)).2.1,s,
    ((step_simple _ _ _ _ _).mp ((u.edges.2 _ _ (n.1 _ s) m).mp e)).2⟩

end IU13B2.Dyadic.InternalTree.Loom

import RelayBigTest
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

theorem coupling_full :
    coupling V V.omega (C V) z r ↔ StepBelow V V.omega (C V) z r := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,s,d⟩
    exact (step_simple _ _ _ _ _).mpr ⟨s,(edge_pair _ _ _ _ _ _ _ _).mpr d⟩
  rintro ⟨p,q,x,y,_,rfl,rfl,l,rfl,u,v,s,J,t,K,e,rfl,rfl,m⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,l,m⟩

theorem real_unique (h : SetAlgebra V H) (p : allSubsets V H)
    (k : V.mem V.omega H) (m : V.mem X H) (l : realPart V H V.omega X) :
    X = C V := by
  apply V.laws.ext
  intro x
  rw [show C V = V.power V.omega from rfl,V.laws.power_spec]
  exact ⟨fun i => (l _ (h.trans _ m _ i)).mp i,fun i => (l _ (p _ k _ i)).mpr i⟩

theorem real_part (r : FirstTrace.Roster V U X P) :
    realPart V U V.omega X := fun _ m =>
  (r.points _).trans ((and_iff_right m).trans (V.laws.power_spec _ _))

def denseHere (V : ZFCModel.{0}) (H o z D : V.obj) :=
  ∀ X, V.mem X H → realPart V H o X →
    (∀ x, V.mem x D → validHere V H o z X x) ∧
    ∀ x, V.mem x H → validHere V H o z X x → ∃ y, V.mem y D ∧ coupling V o X y x

theorem ciDenseHere : codesIn (fun V H r => denseHere V H (r 1) (r 2) (r 0)) :=
  (ciAll (ciImp (ciRealPart (1+1) 0) (ciAnd (ciBall (0+1) (ciValidHere (1+2) (2+2) 1 0)) (ciAll
      (ciImp (ciValidHere (1+2) (2+2) 1 0) (ciBex (0+2) (ciCoupling (1+3) 2 0 1)))))))

theorem full_dense (W : Stock V) (h : SetAlgebra V H) (p : allSubsets V H)
    (k : V.mem V.omega H) (i : V.mem D H) (d : DenseTriples W D) :
    denseHere V H V.omega V.empty D := by
  intro X m x
  obtain rfl := (real_unique h p k m x).symm
  refine ⟨fun _ n => (full_valid W h p m (h.trans _ i _ n)).mpr (d.1 _ n),?_⟩
  intro z u t
  obtain ⟨_,b,q⟩ := d.2 _ ((full_valid W h p m u).mp t)
  exact ⟨_,b,coupling_full.mpr q.2.2⟩

theorem little_dense (h : Basis V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (u : TripleDomain V U P Q T L)
    (d : denseHere V U V.omega V.empty D) : DenseOn V T L D := by
  obtain ⟨j,l⟩ := d _ r.space (real_part r)
  have g : V.sub D T := fun _ i => (local_valid r w u).mp (j _ i)
  refine ⟨g,?_⟩
  intro x m
  have t := h.transitive _ u.stock
  obtain ⟨_,n,k⟩ := l _ (t _ m) ((local_valid r w u).mpr m)
  exact ⟨_,n,(u.edges.2 _ _ (g _ n) m).mpr
    ((coupling_exact ⟨h,r.points⟩ (t _ (g _ n)) (t _ m)).mp k)⟩

end IU13B2.Dyadic.InternalTree.Loom

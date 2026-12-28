import RelayNumber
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

theorem numbered_ops (h : FirstTrace.Fragment V H) (z : numberedSets V H V.omega V.empty) :
    CountOps V H := by
  obtain ⟨k,t,c,d,e⟩ := z
  refine ⟨⟨h.omega,k⟩,?_,?_,fun _ _ a i l => ⟨i,d _ a.1 _ i a.2 l⟩,?_⟩
  · intro A B T a b m p
    exact ⟨m,t _ a.1 _ b.1 _ m a.2 b.2 (fun _ n => (p _).mp n)⟩
  · intro A T a m p
    refine ⟨m,c _ a.1 _ m a.2 (fun _ n => ?_)⟩
    obtain ⟨u,v⟩ := (p _).mp n
    exact ⟨u,(inside_finite h (h.transitive _ m _ n)).mpr v⟩
  intro A a n
  obtain ⟨_,i,r,u⟩ := e _ a.1 a.2 n
  refine ⟨_,i,r,?_⟩
  intro x l
  obtain ⟨_,j,g⟩ := u _ l
  exact ⟨_,j,map_at r g⟩

def onRow (V : ZFCModel.{0}) (P f n x : V.obj) :=
  ∃ p, V.mem p P ∧ V.atPair f n p ∧ Has V p x

theorem ciOnRow (P f n x : Nat) :
    codesIn (fun V _ r => onRow V (r P) (r f) (r n) (r x)) :=
  (ciBex P (ciAnd (ciEntry (f+1) (n+1) 0) (ciHas 0 (x+1))))

def numberedRows (V : ZFCModel.{0}) (H o _z : V.obj) :=
  ∀ P, V.mem P H → ∀ f, V.mem f H → ∀ X, V.mem X H →
    (∀ n, V.mem n o → ∃ D, V.mem D H ∧ injected V H o D ∧
      ∀ x, V.mem x X → onRow V P f n x → V.mem x D) →
    ∃ A, V.mem A H ∧ injected V H o A ∧
      ∀ x, V.mem x H → (V.mem x A ↔ V.mem x X ∧ ∃ n, V.mem n o ∧ onRow V P f n x)

theorem ciNumberedRows : portableLaw numberedRows :=
  (ciAll (ciAll (ciAll (ciImp (ciBall (0+3) (ciSome (ciAnd (ciInjected (0+5) 0) (ciBall 2 (ciImp
      (ciOnRow 5 4 2 0) (ciMem 0 1)))))) (ciSome (ciAnd (ciInjected (0+4) 0) (ciAll (ciIff (ciMem 0
      1) (ciAnd (ciMem 0 2) (ciBex (0+5) (ciOnRow 5 4 0 1)))))))))))

theorem ambient_numbered_rows (h : SetAlgebra V H) (p : allSubsets V H)
    (k : holdsImages V H) (o : V.mem V.omega H) : numberedRows V H V.omega V.empty := by
  intro P _ f _ X m e
  obtain ⟨A,t⟩ := V.cut X (push V.omega (push P (V.env f)))
    (fun s => ∃ n, V.mem n (s 1) ∧ onRow V (s 2) (s 3) n (s 0))
    (by unfold onRow Has; int16410)
  change ∀ x, V.mem x A ↔ V.mem x X ∧ ∃ n, V.mem n V.omega ∧ onRow V P f n x at t
  have a := p _ m _ (fun _ b => ((t _).mp b).1)
  obtain ⟨R,w⟩ := V.relate V.omega A (push P (V.env f))
    (fun s => onRow V (s 2) (s 3) (s 0) (s 1)) (by unfold onRow Has; int16410)
  change V.Rel V.omega A R (onRow V P f) at w
  refine ⟨_,a,count_injected h p k o a ?_,fun _ _ => t _⟩
  apply cover_bound (r := R) (omegaInf V) (V.refl_bound _)
  · intro y b
    obtain ⟨_,n,r,g⟩ := (t _).mp b
    exact ⟨n,r,(w.2 _ _ r b).mpr g⟩
  intro n b D j
  obtain ⟨_,u,l,q⟩ := e _ b
  refine ZFCModel.trans (sub_bound ?_) (SmallIn.count ⟨u,l⟩)
  intro y c
  obtain ⟨i,z⟩ := (j _).mp c
  exact q _ ((t _).mp i).1 ((w.2 _ _ b i).mp z)

end IU13B2.Dyadic.InternalTree.Loom

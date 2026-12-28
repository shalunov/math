import RelayActive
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

def takesSide (V : ZFCModel.{0}) (R L x p : V.obj) :=
  V.atPair L x p ∨ ¬ Bank13B2.common V R L x p

def forkSet (V : ZFCModel.{0}) (R L p q D : V.obj) :=
  ∀ t, V.mem t D ↔ V.mem t R ∧ takesSide V R L t p ∧ takesSide V R L t q

theorem ciSide (R L x p : Nat) :
    codesIn (fun V _ r => takesSide V (r R) (r L) (r x) (r p)) :=
  ciOr (ciEntry L x p) (ciNot (ciBex R
    (ciAnd (ciEntry (L+1) 0 (x+1)) (ciEntry (L+1) 0 (p+1)))))

theorem ciForkSet : codesIn (fun V _ r => forkSet V (r 1) (r 2) (r 3) (r 4) (r 0)) := by
  apply ciChange (ciAll (ciIff (ciMem 0 1) (ciAnd (ciMem 0 2)
    (ciAnd (ciSide 2 3 0 4) (ciSide 2 3 0 5)))))
  intro V H h r m
  exact ⟨fun b t => ⟨fun i => (b _ (h _ (m 0) _ i)).mp i,
    fun i => (b _ (h _ (m 1) _ i.1)).mpr i⟩,fun b t _ => b t⟩

theorem old_fork (c : Collapse V H A U f forms) (h : Universe V k χ H)
    (l : ∀ φ ∈ asks ciForkSet, φ ∈ forms)
    (i : V.mem R A) (j : V.mem L A) (m : V.mem p A) (n : V.mem q A) :
    ∃ D, V.mem D A ∧ forkSet V R L p q D := by
  obtain ⟨D,d⟩ := V.cut R (push R (push L (push p (V.env q))))
    (fun s => takesSide V (s 1) (s 2) (s 0) (s 3) ∧ takesSide V (s 1) (s 2) (s 0) (s 4))
    (by unfold takesSide Bank13B2.common; int16410)
  exact obtain_old c h.transitive ciForkSet l (push R (push L (push p (V.env q))))
    (in_push _ (in_push _ (in_push _ (fun _ => n) m) j) i)
    ⟨_,h.subset (c.hull.inside _ i) (fun _ a => ((d _).mp a).1),d⟩

theorem fork_is_dense (o : OrderOn V R L) (m : V.mem p R) (t : forkSet V R L p q D) :
    DenseOn V R L D := by
  have dec (x p) (i : V.mem x R) : ∃ y, V.mem y R ∧ V.atPair L y x ∧ takesSide V R L y p := by
    by_cases c : Bank13B2.common V R L x p
    · obtain ⟨_,w,l,k⟩ := c
      exact ⟨_,w,l,.inl k⟩
    exact ⟨_,i,o.refl _ i,.inr c⟩
  refine ⟨fun _ a => ((t _).mp a).1,?_⟩
  intro x i
  obtain ⟨y,j,s,e⟩ := dec x p i
  obtain ⟨z,k,l,v⟩ := dec y q j
  refine ⟨_,(t _).mpr ⟨k,?_,v⟩,o.transitive _ _ _ k j i l s⟩
  rcases e with d|d
  · exact .inl (o.transitive _ _ _ k j m l d)
  right
  rintro ⟨_,b,n,r⟩
  exact d ⟨_,b,o.transitive _ _ _ b k j n l,r⟩

end IU13B2.Dyadic.InternalTree.Loom

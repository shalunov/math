import RelayPriorRead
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

def saysYes (V : ZFCModel.{0}) (J R L p q : V.obj) :=
  V.atPair L q p ∨ missesSupport V J R L p q

def doubleFork (V : ZFCModel.{0}) (J R L p q X : V.obj) :=
  ∀ z, V.mem z X ↔ V.mem z R ∧ saysYes V J R L p z ∧ saysYes V J R L q z

theorem ciDoubleFork :
    codesIn (fun V _ r => doubleFork V (r 1) (r 2) (r 3) (r 4) (r 5) (r 0)) := by
  apply ciChange (ciAll (ciIff (ciMem 0 1) (ciAnd (ciMem 0 3) (ciAnd
    (ciOr (ciEntry 4 0 5) (ciMissesSupport 2 3 4 5 0))
    (ciOr (ciEntry 4 0 6) (ciMissesSupport 2 3 4 6 0))))))
  intro V H h r m
  exact ⟨fun t i => ⟨fun k => (t _ (h _ (m 0) _ k)).mp k,
    fun k => (t _ (h _ (m 2) _ k.1)).mpr k⟩,fun t i _ => t i⟩

theorem old_double (c : Collapse V H A U f forms) (h : Universe V k χ H)
    (l : ∀ φ ∈ asks ciDoubleFork, φ ∈ forms)
    (b : V.mem J A) (i : V.mem R A) (j : V.mem L A) (m : V.mem p A) (n : V.mem q A) :
    ∃ X, V.mem X A ∧ doubleFork V J R L p q X := by
  obtain ⟨X,d⟩ := V.cut R (push J (push R (push L (push p (V.env q)))))
    (fun s => saysYes V (s 1) (s 2) (s 3) (s 4) (s 0) ∧ saysYes V (s 1) (s 2) (s 3) (s 5) (s 0))
    (by
      unfold saysYes missesSupport support Bank13B2.Prefix Bank13B2.common
      repeat first | apply D.succEq | apply D.atPair | apply D.atom | apply D.orderedEq
                   | apply D.iff | apply D.every | apply D.both | apply D.some | apply D.neg | apply D.either)
  exact obtain_old c h.transitive ciDoubleFork l (push J (push R (push L (push p (V.env q)))))
    (in_push _ (in_push _ (in_push _ (in_push _ (fun _ => n) m) j) i) b)
    ⟨_,h.subset (c.hull.inside _ i) (fun _ a => ((d _).mp a).1),d⟩

noncomputable def priorRequests := asks ciSupportFork ++ asks ciDoubleFork

end IU13B2.Dyadic.InternalTree.Loom

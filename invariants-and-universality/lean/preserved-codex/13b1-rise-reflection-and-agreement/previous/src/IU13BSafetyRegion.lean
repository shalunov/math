import IU13BLJoined
import AntichainChoice16410

namespace IU13B.ModelBT.Wadge.Safety
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

/-! The lifted safety game has arbitrary states in the model. I
chooses one bit, II must exhibit a legal successor along that bit.
A partial policy for I has an internally well-founded successor relation.
We glue these policies by the least region containing a given state. -/
def Step (M : ZFCModel.{0}) (L R f p q : M.obj) :=
  (M.mem p f ∧ M.atPair R p q) ∨ (¬M.mem p f ∧ M.atPair L p q)

def Trap (M : ZFCModel.{0}) (D L R A f : M.obj) :=
  M.sub A D ∧ M.sub f A ∧
  (∀ p q, M.mem p A → M.mem q D → Step M L R f p q → M.mem q A) ∧
  ∀ B, M.sub B A → (∃ p, M.mem p B) →
    ∃ p, M.mem p B ∧ ∀ q, M.mem q B → ¬Step M L R f p q

def Safe (M : ZFCModel.{0}) (D L R Y : M.obj) :=
  M.sub Y D ∧ ∀ p, M.mem p Y →
    (∃ q, M.mem q Y ∧ M.atPair L p q) ∧ (∃ q, M.mem q Y ∧ M.atPair R p q)

theorem family (M : ZFCModel.{0}) (D L R : M.obj) :
    ∃ F u, (∀ A, M.mem A F ↔ ∃ f, Trap M D L R A f) ∧ M.Map u F (M.power D) ∧
      ∀ A, M.mem A F → Trap M D L R A (M.app u A) := by
  obtain ⟨F,h⟩ := M.cut (M.power D) (push D (push L (M.env R)))
    (fun s => ∃ f, Trap M (s 1) (s 2) (s 3) (s 0) f) (by unfold Trap Step; int16410)
  change ∀ A, M.mem A F ↔ M.mem A (M.power D) ∧ ∃ f, Trap M D L R A f at h
  obtain ⟨G,t⟩ := M.relate F (M.power D) (push D (push L (M.env R)))
    (fun s => Trap M (s 2) (s 3) (s 4) (s 0) (s 1)) (by unfold Trap Step; int16410)
  change M.Rel F (M.power D) G (Trap M D L R) at t
  obtain ⟨u,m,v⟩ := select t (fun A ha => by
    obtain ⟨f,s⟩ := ((h _).mp ha).2
    exact ⟨f,(M.laws.power_spec _ _).mpr (fun _ w => s.1 _ (s.2.1 _ w)),s⟩)
  refine ⟨F,u,fun A => (h _).trans ⟨And.right,?_⟩,m,v⟩
  exact fun ⟨f,s⟩ => ⟨(M.laws.power_spec _ _).mpr s.1,f,s⟩

def First (M : ZFCModel.{0}) (F r p A : M.obj) :=
  M.mem A F ∧ M.mem p A ∧ ∀ B, M.mem B F → M.mem p B → ¬M.atPair r B A

theorem first (w : M.WellOrder F r) (hp : M.mem p (M.sUnion F)) : ∃ A, First M F r p A := by
  obtain ⟨A,h,m⟩ := (M.laws.union_spec _ _).mp hp
  obtain ⟨B,b⟩ := M.cut F (M.env p) (fun s => M.mem (s 1) (s 0)) (by int16410)
  change ∀ A, M.mem A B ↔ M.mem A F ∧ M.mem p A at b
  obtain ⟨U,l,t⟩ := w.least B (fun _ k => ((b _).mp k).1) ⟨A,(b _).mpr ⟨h,m⟩⟩
  exact ⟨U,((b _).mp l).1,((b _).mp l).2,fun _ v z => t _ ((b _).mpr ⟨v,z⟩)⟩

theorem first_policy (w : M.WellOrder F r) (m : M.Map u F (M.power D)) :
    ∃ f, M.sub f (M.sUnion F) ∧ ∀ p A, First M F r p A → (M.mem p f ↔ M.mem p (M.app u A)) := by
  obtain ⟨f,t⟩ := M.cut (M.sUnion F) (push F (push r (M.env u)))
    (fun s => ∃ A g, First M (s 1) (s 2) (s 0) A ∧ M.atPair (s 3) A g ∧ M.mem (s 0) g)
    (by unfold First; int16410)
  change ∀ p, M.mem p f ↔ M.mem p (M.sUnion F) ∧ ∃ A g, First M F r p A ∧
    M.atPair u A g ∧ M.mem p g at t
  refine ⟨f,fun _ h => ((t _).mp h).1,?_⟩
  intro p A v
  constructor
  · intro h
    obtain ⟨_,B,g,b,k,q⟩ := (t _).mp h
    have eq := ((w.trich _ _ b.1 v.1).resolve_right (fun z => z.elim
      (v.2.2 _ b.1 b.2.1) (b.2.2 _ v.1 v.2.1)))
    rw [←eq,map_at m k]
    exact q
  exact fun q => (t _).mpr ⟨(M.laws.union_spec _ _).mpr ⟨_,v.1,v.2.1⟩,_,_,v,(m.2 _ v.1).2,q⟩

end IU13B.ModelBT.Wadge.Safety

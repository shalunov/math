import IU4102LockedBanks
import IU4102TwoTriangleTails
import IU4102JointCylinderService
import IU4102NativeMoveCommonPrefix
import IU4102NativeRigidPrefix
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U h D₀ D₂ Y Y' Z : V}
variable {I z o e N X p b d : V}
variable {priv₀ local₀ local₂ : Prop}

/-- Exact shared entries of the two lower active rows, including the
links from classes that have no partners on the other wing. -/
def LockedRows (k i c D Y : V) : Prop :=
  RawBelow D Y k ∧ (∀ t x, Incident c t → (rel D k t x ↔ rel Y k t x)) ∧
    ∀ m t, Incident c t → (LinkBit D i m t ↔ LinkBit Y i m t)

theorem JointBanks.lockedRows (H : ZF V) (trees : AddressTrees w a L W)
    (_chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a) (ki : succ k i) (_ij : succ i j) (ia : i ∈ a)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (fixed : Stationary U₀) (diag : IdentityLabels w h)
    (joint : JointBanks w a L W k i j c₃ c₀ h p₀ h h e₂ e₀ U₀ U)
    (seed : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂)
    (mv : DiagramMove w a L W U D₂ Y) : LockedRows k i c₀ D₂ Y := by
  obtain ⟨low,lock,group,_⟩ := joint.locked wing mid fixed diag
  have station {t : V} (inc : Incident c₀ t) : rel U k t t := by
    obtain ⟨r,rt⟩ := inc
    obtain ⟨n,tn⟩ := mv.per.defined ka (typed mid.common.labels rt).2
    exact (lock t n ⟨r,rt⟩ tn).symm ▸ tn
  refine ⟨mv.rawBelowOfFixed H trees ka low,?_,?_⟩
  · intro t x inc
    have tt := station inc
    have keep := fun {y : V} (ty : rel D₂ k t y) =>
      mv.cellUnchangedOfLowerFixed H trees low tt ty
    refine ⟨keep,fun tx => ?_⟩
    obtain ⟨y,ty⟩ := mv.source.cellAt ka (mv.per.types tt).2.1
    exact mv.target.cellUnique (keep ty) tx ▸ ty
  intro m t inc
  by_cases mw : m ∈ w
  · obtain ⟨n,nm⟩ := mv.per.ontoAt ia mw
    have tt := station inc
    obtain ⟨r,rt⟩ := inc
    have same := seed.2.2.2.1 n m t (group n m nm) ⟨r,rt,rt⟩
    exact same.symm.trans (mv.link H ki nm tt)
  apply iff_of_false
  · rintro ⟨_,⟨f,df,mx⟩,_⟩
    exact mw (typed (mv.source.roster df) mx).1
  rintro ⟨_,⟨f,df,mx⟩,_⟩
  exact mw (typed (mv.target.roster df) mx).1

/-- At and above j the splice reads the target itself, so there is
no condition on the top links of the moving diagram. -/
theorem LockedRows.near (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ki : succ k i) (ij : succ i j)
    (yx : Y ∈ X) (zx : Z ∈ X) (_y'x : Y' ∈ X)
    (left : LockedRows k i c₀ D₂ Y) (right : LockedRows k i c₀ D₂ Z)
    (bound : ∀ q r m n, q ∈ d → CellPosition w I z o N q r m n → m ∈ b ∧ n ∈ b)
    (rect : PrivateSlots k c₀ b Y Z ∧ ∀ m t, m ∈ b → t ∈ b → ¬ Incident c₀ t →
      (LinkBit Y i m t ↔ LinkBit Z i m t))
    (pre : RawBelow Y Y' j) (post : RawAfter a Z Y' j) :
    Near w I z o N d Y' Z := by
  have ry := (chart.space _).mp yx
  have rz := (chart.space _).mp zx
  intro q r m n x y qd pos mx my
  by_cases rj : r ∈ j
  · have ym := (relReplace (pre _ rj) _ _).mpr mx
    obtain ⟨mb,nb⟩ := bound _ _ _ _ qd pos
    rcases (ij _).mp rj with ri|rfl
    · rcases (ki _).mp ri with rk|rfl
      · cases rz.cellUnique ((relReplace (right.1 _ rk) _ _).mp
          ((relReplace (left.1 _ rk) _ _).mpr ym)) my
        exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩
      by_cases inc : Incident c₀ m
      · cases rz.cellUnique ((right.2.1 m _ inc).mp ((left.2.1 m _ inc).mpr ym)) my
        exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩
      have read := rect.1 m mb inc x y ym my
      exact ⟨read.1 n nb,fun lim' v => read.2 lim' n v nb⟩
    have same : LinkBit Y r m n ↔ LinkBit Z r m n := by
      by_cases inc : Incident c₀ n
      · exact (left.2.2 m n inc).symm.trans (right.2.2 m n inc)
      exact rect.2 m n mb nb inc
    refine ⟨(succBit ki x n).trans (Iff.trans ?_ (succBit ki y n).symm),
      fun li => (li.2 ⟨k,ki⟩).elim⟩
    constructor
    · intro nx
      obtain ⟨v,mv,nv⟩ := same.mp ⟨x,ym,nx⟩
      exact rz.cellUnique mv my ▸ nv
    intro ny
    obtain ⟨v,mv,nv⟩ := same.mpr ⟨y,my,ny⟩
    exact ry.cellUnique mv ym ▸ nv
  cases rz.cellUnique ((relReplace (post _ (pos.extent bank).2.1 rj) _ _).mpr mx) my
  exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩

#print axioms JointBanks.lockedRows
#print axioms LockedRows.near
end IU4102.Native

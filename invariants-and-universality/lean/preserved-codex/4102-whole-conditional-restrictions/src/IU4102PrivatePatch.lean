import IU4102HighLift
import IU4102JointKeepCells
import IU4102JointCylinderMatch
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o e N X p k i j S U D₂ Y Z T Y₃ c₀ b d : V}

theorem SameSplit.links (same : SameSplit i Z T) (m n : V) :
    LinkBit Z i m n ↔ LinkBit T i m n :=
  exists_congr fun v => and_congr_left' (relReplace same m v)

/-- One finite neighborhood controls all marked targets at k and i.
The splice retains both new rows and restores the old upper links.
It works simultaneously for every subsequent rectangle size. -/
theorem MarkBank.privatePatch (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (marks : MarkBank w a L W S) (mv : DiagramMove w a L W U D₂ Y) (c₀ : V) :
    ∃ l h, l ∈ w ∧ h ∈ w ∧ ∀ Z, Z ∈ X → Near w I z o N l Y Z → KeepsCells k h Y Z →
      ∃ T, RawAddressData w a T ∧ SameSplit k Z T ∧ SameSplit i Z T ∧
        ∀ b, b ∈ w → PrivateRead k i c₀ b S U Y T ∧ OldUpper i j b S U Y T := by
  have hw := trees.nats
  have ha := trees.height
  have ka := ha.1 _ ia _ (succMem ki)
  obtain ⟨h₀,w₀,free₀⟩ := marks.freeAfter H trees mv.per ka
  obtain ⟨h₁,w₁,free₁⟩ := marks.freeAfter H trees mv.per ia
  obtain ⟨h,hw',sub₀,sub₁⟩ := jointLength H hw w₀ w₁
  obtain ⟨l,lw,block⟩ := finiteBlock H hw num bank k i j hw'
  refine ⟨l,h,lw,hw',?_⟩
  intro Z zx near keep
  obtain ⟨T,tx,low,high⟩ := chart.highSplice H ha (succLt H ha ij ia)
    zx ((chart.space _).mpr mv.target)
  have raw := (chart.space _).mp tx
  have zk : SameSplit k Z T := low k ((ij k).mpr (.inl (succMem ki)))
  have zi : SameSplit i Z T := low i (succMem ij)
  have yj : SameSplit j Y T := by
    by_cases ja : j ∈ a
    · exact high j ja (noSelfMem H j)
    exact fun _ => iff_of_false (fun v => ja (typed mv.target.family v).1)
      (fun v => ja (typed raw.family v).1)
  refine ⟨T,raw,zk,zi,?_⟩
  intro b _
  refine ⟨?_,fun _ r _ _ q _ => yj.links q r⟩
  intro m t sm mt _ _
  have th := sub₀ t (Classical.byContradiction fun no => free₀ t no ⟨m,sm,mt⟩)
  constructor
  · intro x y tx ty
    cases raw.cellUnique ((relReplace zk t x).mp (keep _ _ th tx)) ty
    exact ⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  intro n r sn nr
  have rh := sub₁ r (Classical.byContradiction fun no => free₁ r no ⟨n,sn,nr⟩)
  obtain ⟨q,pos⟩ := bank.position H hw num ia (mv.per.types nr).2.2 (mv.per.types mt).2.2
  exact (near.keepsLink mv.target ((chart.space _).mp zx) bank ki
    (block _ _ _ rh th (.inr (.inl pos))) pos).trans (zi.links r t)

/-- Read the private part of the rectangle back on the unspliced target. -/
theorem PrivateRectangle.privateWindow (rect : PrivateRectangle k i j c₀ b b Y₃ T)
    (zk : SameSplit k Z T) (zi : SameSplit i Z T) :
    PrivateSlots k c₀ b Y₃ Z ∧ ∀ t r, t ∈ b → r ∈ b → ¬ Incident c₀ r →
      (LinkBit Y₃ i t r ↔ LinkBit Z i t r) :=
  ⟨fun t tb priv x y tx ty => rect.1 t tb priv x y tx ((relReplace zk t y).mp ty),
    fun t r tb rb priv => ((rect.2 t r tb rb).1 priv).trans (zi.links t r).symm⟩

/-- A slot bound transfers this agreement to all private positions below d. -/
theorem PrivateRectangle.privateNear (rect : PrivateRectangle k i j c₀ b b Y₃ T)
    (zk : SameSplit k Z T) (zi : SameSplit i Z T)
    (bound : ∀ q r m n, q ∈ d → CellPosition w I z o N q r m n → m ∈ b ∧ n ∈ b) :
    (∀ q m n x y, q ∈ d → CellPosition w I z o N q k m n → ¬ Incident c₀ m →
      rel Y₃ k m x → rel Z k m y → DigitAt k n x y) ∧
    (∀ q m n, q ∈ d → CellPosition w I z o N q i m n → ¬ Incident c₀ n →
      (LinkBit Y₃ i m n ↔ LinkBit Z i m n)) := by
  obtain ⟨slots,links⟩ := rect.privateWindow zk zi
  constructor
  · intro q m n x y qd pos priv mx my'
    obtain ⟨mb,nb⟩ := bound _ _ _ _ qd pos
    have read := slots m mb priv x y mx my'
    exact ⟨read.1 n nb,fun lk v => read.2 lk n v nb⟩
  intro q m n qd pos
  obtain ⟨mb,nb⟩ := bound _ _ _ _ qd pos
  exact links m n mb nb

#print axioms SameSplit.links
#print axioms MarkBank.privatePatch
#print axioms PrivateRectangle.privateWindow
#print axioms PrivateRectangle.privateNear
end IU4102.Native

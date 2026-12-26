import IUFixedBounded
import IUFixedFraction

/-!
# Ground calculus of dyadic lower bounds

A query consists of a cylinder number and a fraction. A derivation for
a countable union uses a child or splits the cylinder into its two sons,
with a strict rational lower estimate on their mean. Both subderivations
have smaller natural labels. All bounds on sets of tables are internal
power sets. The bounded formulas are used through derived Separation.
-/

set_option autoImplicit false
noncomputable section
namespace IU1082.Conventional.Calculus
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet
abbrev Z := ZFSet.{0}

structure Data (α : Type*) where
  w : α
  z : α
  o : α
  q0 : α
  q1 : α
  Q : α
  A : α
  T : α
  L : α
  R : α
  H : α
  P : α
  D : α
  Y : α
  K : α
  J : α

namespace Data
variable (a : Data Z)

def Bit (i k q : Z) : Prop :=
  q = a.q0 ∨ (pair k i ∈ a.H ∧ pair q (pair a.q1 a.q1) ∈ a.T) ∨
   (∃ n ∈ a.w, ∃ j ∈ a.w, pair (pair n j) k ∈ a.P ∧ i ∉ n ∧ pair q (pair a.q1 a.q0) ∈ a.T)

def Neg (v k q : Z) : Prop :=
  q = a.q0 ∨ ∃ r ∈ a.Q, pair q r ∈ a.A ∧ pair k r ∉ v

def Leaf (F g k q : Z) : Prop :=
  ∃ i ∈ a.w, ∃ x ∈ a.D, ∃ v ∈ a.Y, pair i x ∈ g ∧ pair x v ∈ F ∧ pair k q ∈ v

def Split (d h k q : Z) : Prop :=
  ∃ l ∈ a.w, ∃ r ∈ a.w, ∃ u ∈ a.Q, ∃ v ∈ a.Q, ∃ b ∈ h, ∃ c ∈ h,
    pair k l ∈ a.L ∧ pair k r ∈ a.R ∧ pair q (pair u v) ∈ a.T ∧
    pair b (pair l u) ∈ d ∧ pair c (pair r v) ∈ d

def Derivation (F g d : Z) : Prop :=
  ∀ h ∈ a.w, ∀ k ∈ a.w, ∀ q ∈ a.Q, pair h (pair k q) ∈ d →
    a.Leaf F g k q ∨ a.Split d h k q

def Join (F g k q : Z) : Prop :=
  ∃ d ∈ a.J, a.Derivation F g d ∧ ∃ h ∈ a.w, pair h (pair k q) ∈ d

def Row (y : Z) (p : Z → Z → Prop) : Prop :=
  ∀ k ∈ a.w, ∀ q ∈ a.Q, pair k q ∈ y ↔ p k q

def Step (F x y : Z) : Prop :=
  (x ∈ a.w ∧ a.Row y (a.Bit x)) ∨
  (∃ t ∈ a.D, ∃ v ∈ a.Y, x = pair a.z t ∧ pair t v ∈ F ∧ a.Row y (a.Neg v)) ∨
  (∃ g ∈ a.D, ∃ f ∈ a.K, x = pair a.o g ∧ (∀ e ∈ f, e ∈ F) ∧
    (∀ i ∈ a.w, ∃ t ∈ a.D, ∃ v ∈ a.Y, pair i t ∈ g ∧ pair t v ∈ f) ∧
    a.Row y (a.Join f g))

def Valid (F : Z) : Prop := ∀ e ∈ F, ∃ x ∈ a.D, ∃ y ∈ a.Y, e = pair x y ∧ a.Step F x y

end Data

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies
local infix:20 " ⟺ₘ " => equiv

namespace Data
variable (a : Data Tm)

def bitF (i k q : Tm) : Fm :=
  (q ≐ₘ a.q0) ∨ₘ (pack k i ∊ₘ a.H ∧ₘ pack q (pack a.q1 a.q1) ∊ₘ a.T) ∨ₘ
   (Eb a.w fun n => Eb a.w fun j => pack (pack n j) k ∊ₘ a.P ∧ₘ negation (i ∊ₘ n) ∧ₘ
     pack q (pack a.q1 a.q0) ∊ₘ a.T)

def negF (v k q : Tm) : Fm :=
  q ≐ₘ a.q0 ∨ₘ Eb a.Q fun r => pack q r ∊ₘ a.A ∧ₘ negation (pack k r ∊ₘ v)

def leafF (F g k q : Tm) : Fm :=
  Eb a.w fun i => Eb a.D fun x => Eb a.Y fun v =>
    pack i x ∊ₘ g ∧ₘ pack x v ∊ₘ F ∧ₘ pack k q ∊ₘ v

def splitF (d h k q : Tm) : Fm :=
  Eb a.w fun l => Eb a.w fun r => Eb a.Q fun u => Eb a.Q fun v => Eb h fun b => Eb h fun c =>
    pack k l ∊ₘ a.L ∧ₘ pack k r ∊ₘ a.R ∧ₘ pack q (pack u v) ∊ₘ a.T ∧ₘ
    pack b (pack l u) ∊ₘ d ∧ₘ pack c (pack r v) ∊ₘ d

def joinF (F g k q : Tm) : Fm :=
  Eb a.J fun d =>
    (Ab a.w fun h => Ab a.w fun l => Ab a.Q fun u => pack h (pack l u) ∊ₘ d ⟹ₘ
      a.leafF F g l u ∨ₘ a.splitF d h l u) ∧ₘ
    Eb a.w fun h => pack h (pack k q) ∊ₘ d

def rowF (y : Tm) (p : Tm → Tm → Fm) : Fm :=
  Ab a.w fun k => Ab a.Q fun q => pack k q ∊ₘ y ⟺ₘ p k q

def validF (F : Tm) : Fm :=
  Ab F fun e => Eb a.D fun x => Eb a.Y fun y => e ≐ₘ pack x y ∧ₘ
   ((x ∊ₘ a.w ∧ₘ a.rowF y (a.bitF x)) ∨ₘ
    (Eb a.D fun t => Eb a.Y fun v => x ≐ₘ pack a.z t ∧ₘ pack t v ∊ₘ F ∧ₘ a.rowF y (a.negF v)) ∨ₘ
    (Eb a.D fun g => Eb a.K fun f => x ≐ₘ pack a.o g ∧ₘ (Ab f fun b => b ∊ₘ F) ∧ₘ
      (Ab a.w fun i => Eb a.D fun t => Eb a.Y fun v => pack i t ∊ₘ g ∧ₘ pack t v ∊ₘ f) ∧ₘ
      a.rowF y (a.joinF f g)))

def selectF (p : Tm → Tm → Fm) (x : Tm) : Fm :=
  Eb a.w fun k => Eb a.Q fun q => x ≐ₘ pack k q ∧ₘ p k q

def args (i : ℕ) : Data Tm :=
  let t : ℕ → Tm := fun j n => .var (n + (i+j))
  ⟨t 0,t 1,t 2,t 3,t 4,t 5,t 6,t 7,t 8,t 9,t 10,t 11,t 12,t 13,t 14,t 15⟩

def params (b : Data Z) : List Z :=
  [b.w,b.z,b.o,b.q0,b.q1,b.Q,b.A,b.T,b.L,b.R,b.H,b.P,b.D,b.Y,b.K,b.J]

def full (b : Data Z) : Z := sUnion (ZFSet.sep b.Valid b.K)

end Data

def arg (i : ℕ) : Tm := fun n => .var (n+i)
def unit : Frac := ⟨1,1,by decide⟩
def origin : Frac := ⟨0,1,by decide⟩

structure Setup (M : Z) (a : Data Z) : Prop where
  ops : BoundedOps M
  mem : ∀ x ∈ a.params, x ∈ M
  w : a.w = ZFSet.omega
  z : a.z = nat 0
  o : a.o = nat 1
  q0 : a.q0 = origin.code
  q1 : a.q1 = unit.code
  Q : ∀ z, z ∈ a.Q ↔ ∃ q : Frac, q.code = z
  A : ∀ q r : Frac, pair q.code r.code ∈ a.A ↔ q.val + r.val < 1
  T : ∀ q r u : Frac, pair q.code (pair r.code u.code) ∈ a.T ↔ 2 * q.val < r.val + u.val
  children : ∀ (n : ℕ) (s : Fin n → Bool) (k : ℕ),
    (pair (nat (Dyadic.number s)) (nat k) ∈ a.L ↔ Dyadic.number (Fin.snoc s false) = k) ∧
    (pair (nat (Dyadic.number s)) (nat k) ∈ a.R ↔ Dyadic.number (Fin.snoc s true) = k)
  H : ∀ (n : ℕ) (s : Fin n → Bool) (i : ℕ),
    pair (nat (Dyadic.number s)) (nat i) ∈ a.H ↔ ∃ hi : i < n, s ⟨i,hi⟩ = true
  P : ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ a.P ↔ Nat.pair i j = k
  tr : a.D.IsTransitive
  rows : ∀ y ∈ M, y ∈ a.Y ↔ y ⊆ prod a.w a.Q
  graphs : ∀ F ∈ M, F ∈ a.K ↔ F ⊆ prod a.D a.Y
  proofs : ∀ d ∈ M, d ∈ a.J ↔ d ⊆ prod a.w (prod a.w a.Q)

namespace Setup
variable {M : Z} {a : Data Z} (S : Setup M a)
include S

theorem index {i} (hi : i ∈ a.w) : ∃ n, nat n = i := by
  rw [S.w,omega_eq_nat_range] at hi
  exact ZFSet.mem_range.mp hi

theorem wn (i : ℕ) : nat i ∈ a.w := S.w.symm ▸ nat_omega i

theorem frac (q : Frac) : q.code ∈ a.Q := (S.Q _).mpr ⟨q,rfl⟩
theorem memw : a.w ∈ M := S.mem _ (by simp [Data.params])
theorem memQ : a.Q ∈ M := S.mem _ (by simp [Data.params])
theorem memD : a.D ∈ M := S.mem _ (by simp [Data.params])
theorem memK : a.K ∈ M := S.mem _ (by simp [Data.params])
theorem memY : a.Y ∈ M := S.mem _ (by simp [Data.params])
theorem memJ : a.J ∈ M := S.mem _ (by simp [Data.params])

theorem full_mem : a.full ∈ M :=
  S.ops.sUnion (S.ops.transfer ((Data.args 1).validF (arg 0) 0) (by decide) a.params S.mem
    S.memK a.Valid (fun _ _ => Iff.rfl))

theorem makeRow (p : Z → Z → Prop) (v : List Z) (hv : ∀ z ∈ v, z ∈ M)
    (φ : Formula) (hb : isBounded φ)
    (e : ∀ z, φ.eval M (z :: (v ++ a.params)) ↔ ∃ k ∈ a.w, ∃ q ∈ a.Q, z = pair k q ∧ p k q) :
    ∃ y ∈ a.Y, a.Row y p := by
  let D := prod a.w a.Q
  let pred (z : Z) := ∃ k ∈ a.w, ∃ q ∈ a.Q, z = pair k q ∧ p k q
  have hm : ZFSet.sep pred D ∈ M := S.ops.transfer φ hb _ (fun x hx =>
    (List.mem_append.mp hx).elim (hv x) (S.mem x)) (S.ops.prod S.memw S.memQ) pred (fun z _ => e z)
  refine ⟨_,(S.rows _ hm).mpr (fun {_} hz => (mem_sep.mp hz).1),?_⟩
  intro k hk q hq
  rw [mem_sep]
  constructor
  · rintro ⟨_,x,_,y,_,eq,r⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact r
  · exact fun r => ⟨pair_mem_prod.mpr ⟨hk,hq⟩,k,hk,q,hq,rfl,r⟩

theorem bitRow {x} (hx : x ∈ a.w) : ∃ y ∈ a.Y, a.Row y (a.Bit x) :=
  S.makeRow _ [x] (by simpa using S.ops.transitive.mem_trans hx S.memw)
    ((Data.args 2).selectF ((Data.args 2).bitF (arg 1)) (arg 0) 0) (by decide) (fun _ => Iff.rfl)

theorem negRow {v} (hv : v ∈ a.Y) : ∃ y ∈ a.Y, a.Row y (a.Neg v) :=
  S.makeRow _ [v] (by simpa using S.ops.transitive.mem_trans hv S.memY)
    ((Data.args 2).selectF ((Data.args 2).negF (arg 1)) (arg 0) 0) (by decide) (fun _ => Iff.rfl)

theorem joinRow {g} (hg : g ∈ a.D) : ∃ y ∈ a.Y, a.Row y (a.Join a.full g) :=
  S.makeRow _ [a.full,g] (by simp [S.full_mem,S.ops.transitive.mem_trans hg S.memD])
    ((Data.args 3).selectF ((Data.args 3).joinF (arg 1) (arg 2)) (arg 0) 0)
    (by decide) (fun _ => Iff.rfl)

end Setup
end IU1082.Conventional.Calculus

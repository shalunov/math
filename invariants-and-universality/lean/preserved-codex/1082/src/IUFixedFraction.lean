import IUFixedBounded
import IUFixedPool

/-!
# Internal tables of exact rational comparisons

Use all pairs of natural numbers with positive denominator. No reduction
to lowest terms or interpretation of real numbers inside the model is needed.
-/

set_option autoImplicit false
noncomputable section

namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

structure Frac where
  a : ℕ
  b : ℕ
  pos : 0 < b

def Frac.val (q : Frac) : ℝ := (q.a : ℝ) / q.b

def Frac.code (q : Frac) : ZFSet.{0} := pair (nat q.a) (nat q.b)

namespace FractionSchema

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both

private def positiveF (w zero z : Tm) : Fm :=
  Eb w fun a => Eb w fun b => z ≐ₘ pack a b ∧ₘ zero ∊ₘ b

private def sumF (w p m a b c d x y : Tm) : Fm :=
  Eb w fun u => Eb w fun v => Pool.cell m a d u ∧ₘ Pool.cell m b c v ∧ₘ
    Pool.cell p u v x ∧ₘ Pool.cell m b d y

private def belowF (w p m z : Tm) : Fm :=
  Eb w fun a => Eb w fun b => Eb w fun c => Eb w fun d =>
    z ≐ₘ pack (pack a b) (pack c d) ∧ₘ Eb w fun x => Eb w fun y =>
      sumF w p m a b c d x y ∧ₘ x ∊ₘ y

private def twiceF (w p m z : Tm) : Fm :=
  Eb w fun a => Eb w fun b => Eb w fun c => Eb w fun d => Eb w fun e => Eb w fun f =>
    z ≐ₘ pack (pack a b) (pack (pack c d) (pack e f)) ∧ₘ
    Eb w fun x => Eb w fun y => Eb w fun j => Eb w fun l => Eb w fun r =>
      sumF w p m c d e f x y ∧ₘ Pool.cell p a a j ∧ₘ
      Pool.cell m j y l ∧ₘ Pool.cell m x b r ∧ₘ l ∊ₘ r

private abbrev Z := ZFSet.{0}

private def Positive (z : Z) : Prop :=
  ∃ a ∈ ZFSet.omega, ∃ b ∈ ZFSet.omega, z = pair a b ∧ nat 0 ∈ b

private def SumCode (p m a b c d x y : Z) : Prop :=
  ∃ u ∈ ZFSet.omega, ∃ v ∈ ZFSet.omega, pair (pair a d) u ∈ m ∧ pair (pair b c) v ∈ m ∧
    pair (pair u v) x ∈ p ∧ pair (pair b d) y ∈ m

private def Below (p m z : Z) : Prop :=
  ∃ a ∈ ZFSet.omega, ∃ b ∈ ZFSet.omega, ∃ c ∈ ZFSet.omega, ∃ d ∈ ZFSet.omega,
    z = pair (pair a b) (pair c d) ∧ ∃ x ∈ ZFSet.omega, ∃ y ∈ ZFSet.omega,
      SumCode p m a b c d x y ∧ x ∈ y

private def Twice (p m z : Z) : Prop :=
  ∃ a ∈ ZFSet.omega, ∃ b ∈ ZFSet.omega, ∃ c ∈ ZFSet.omega, ∃ d ∈ ZFSet.omega,
    ∃ e ∈ ZFSet.omega, ∃ f ∈ ZFSet.omega,
    z = pair (pair a b) (pair (pair c d) (pair e f)) ∧
    ∃ x ∈ ZFSet.omega, ∃ y ∈ ZFSet.omega, ∃ j ∈ ZFSet.omega,
    ∃ l ∈ ZFSet.omega, ∃ r ∈ ZFSet.omega,
      SumCode p m c d e f x y ∧ pair (pair a a) j ∈ p ∧
      pair (pair j y) l ∈ m ∧ pair (pair x b) r ∈ m ∧ l ∈ r

private theorem nat_lt (x y : ℕ) : nat x ∈ nat y ↔ x < y := by
  rw [nat,nat,Ordinal.toZFSet_mem_toZFSet_iff,Nat.cast_lt]

private theorem pos_real (q : Frac) : (0 : ℝ) < q.b := by exact_mod_cast q.pos

private theorem below_real (q r : Frac) :
    q.val + r.val < 1 ↔ q.a * r.b + q.b * r.a < q.b * r.b := by
  rw [Frac.val,Frac.val,div_add_div _ _ (pos_real q).ne' (pos_real r).ne',
    div_lt_iff₀ (mul_pos (pos_real q) (pos_real r)),one_mul]
  exact_mod_cast Iff.rfl

private theorem twice_real (q r u : Frac) :
    2 * q.val < r.val + u.val ↔
      (q.a + q.a) * (r.b * u.b) < (r.a * u.b + r.b * u.a) * q.b := by
  rw [Frac.val,Frac.val,Frac.val,div_add_div _ _ (pos_real r).ne' (pos_real u).ne',
    ← mul_div_assoc,div_lt_div_iff₀ (pos_real q) (mul_pos (pos_real r) (pos_real u)),two_mul]
  exact_mod_cast Iff.rfl

variable {M p m : Z}
    (plus : ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ p ↔ i + j = k)
    (times : ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ m ↔ i * j = k)

include plus times

private theorem sum_iff (a b c d : ℕ) {x y : Z} (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) :
    SumCode p m (nat a) (nat b) (nat c) (nat d) x y ↔
      nat (a*d + b*c) = x ∧ nat (b*d) = y := by
  obtain ⟨i,rfl⟩ := Pool.omega_cases hx
  obtain ⟨j,rfl⟩ := Pool.omega_cases hy
  simp only [nat_injective.eq_iff]
  constructor
  · rintro ⟨u,hu,v,hv,h₁,h₂,h₃,h₄⟩
    obtain ⟨l,rfl⟩ := Pool.omega_cases hu
    obtain ⟨r,rfl⟩ := Pool.omega_cases hv
    obtain rfl := (times _ _ _).mp h₁
    obtain rfl := (times _ _ _).mp h₂
    exact ⟨(plus _ _ _).mp h₃,(times _ _ _).mp h₄⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,nat_omega (a*d),_,nat_omega (b*c),(times _ _ _).mpr rfl,
      (times _ _ _).mpr rfl,(plus _ _ _).mpr rfl,(times _ _ _).mpr rfl⟩

private theorem below_iff (q r : Frac) :
    Below p m (pair q.code r.code) ↔ q.val + r.val < 1 := by
  rw [below_real,← nat_lt]
  constructor
  · rintro ⟨a,_,b,_,c,_,d,_,eq,x,hx,y,hy,hs,lt⟩
    obtain ⟨e,f⟩ := pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp f
    obtain ⟨rfl,rfl⟩ := (sum_iff plus times _ _ _ _ hx hy).mp hs
    exact lt
  · intro lt
    exact ⟨_,nat_omega q.a,_,nat_omega q.b,_,nat_omega r.a,_,nat_omega r.b,rfl,
      _,nat_omega _,_,nat_omega _,(sum_iff plus times _ _ _ _ (nat_omega _) (nat_omega _)).mpr
        ⟨rfl,rfl⟩,lt⟩

private theorem twice_iff (q r u : Frac) :
    Twice p m (pair q.code (pair r.code u.code)) ↔ 2 * q.val < r.val + u.val := by
  rw [twice_real,← nat_lt]
  constructor
  · rintro ⟨a,_,b,_,c,_,d,_,e,_,f,_,eq,x,hx,y,hy,j,hj,l,hl,k,hk,hs,ha,hm,hn,lt⟩
    obtain ⟨eq₁,eq'⟩ := pair_inj.mp eq
    obtain ⟨eq₂,eq₃⟩ := pair_inj.mp eq'
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq₁
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq₂
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq₃
    obtain ⟨rfl,rfl⟩ := (sum_iff plus times _ _ _ _ hx hy).mp hs
    obtain ⟨i,rfl⟩ := Pool.omega_cases hj
    obtain ⟨s,rfl⟩ := Pool.omega_cases hl
    obtain ⟨t,rfl⟩ := Pool.omega_cases hk
    obtain rfl := (plus _ _ _).mp ha
    obtain rfl := (times _ _ _).mp hm
    obtain rfl := (times _ _ _).mp hn
    exact lt
  · intro lt
    exact ⟨_,nat_omega q.a,_,nat_omega q.b,_,nat_omega r.a,_,nat_omega r.b,
      _,nat_omega u.a,_,nat_omega u.b,rfl,_,nat_omega (r.a*u.b + r.b*u.a),
      _,nat_omega (r.b*u.b),_,nat_omega (q.a+q.a),_,nat_omega _,_,nat_omega _,
      (sum_iff plus times _ _ _ _ (nat_omega _) (nat_omega _)).mpr ⟨rfl,rfl⟩,
      (plus _ _ _).mpr rfl,(times _ _ _).mpr rfl,(times _ _ _).mpr rfl,lt⟩

end FractionSchema

open FractionSchema

theorem fractions_of_sentences {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (hp : ∀ s ∈ poolSentences, s.Realize M []) (B : BoundedOps M) :
    ∃ Q ∈ M, (∀ z, z ∈ Q ↔ ∃ q : Frac, q.code = z) ∧
      ∃ A ∈ M, ∃ T ∈ M, (∀ q r : Frac, pair q.code r.code ∈ A ↔ q.val + r.val < 1) ∧
        (∀ q r u : Frac, pair q.code (pair r.code u.code) ∈ T ↔ 2 * q.val < r.val + u.val) := by
  have hw := B.infinity
  have h0 := P.down hw (nat_omega 0)
  obtain ⟨p,hp',plus⟩ := addTable P hM hp hw
  obtain ⟨m,hm,times⟩ := mulTable P hM hp hw
  let Q := ZFSet.sep Positive (prod ZFSet.omega ZFSet.omega)
  have hQ : Q ∈ M := B.transfer (positiveF (bound 0) (bound 1) (bound 2) 3)
    (by decide) [nat 0,ZFSet.omega]
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]
        rintro _ (rfl | rfl) <;> assumption)
    (B.prod hw hw) Positive (fun _ _ => Iff.rfl)
  have memQ (z : ZFSet.{0}) : z ∈ Q ↔ ∃ q : Frac, q.code = z := by
    rw [show Q = ZFSet.sep Positive (prod ZFSet.omega ZFSet.omega) from rfl,mem_sep]
    constructor
    · rintro ⟨_,a,ha,b,hb,rfl,hpos⟩
      obtain ⟨x,rfl⟩ := Pool.omega_cases ha
      obtain ⟨y,rfl⟩ := Pool.omega_cases hb
      exact ⟨⟨x,y,(nat_lt _ _).mp hpos⟩,rfl⟩
    · rintro ⟨q,rfl⟩
      exact ⟨pair_mem_prod.mpr ⟨nat_omega q.a,nat_omega q.b⟩,_,nat_omega q.a,
        _,nat_omega q.b,rfl,(nat_lt _ _).mpr q.pos⟩
  have hcode (q : Frac) := (memQ _).mpr ⟨q,rfl⟩
  have params : ∀ z ∈ [m,p,ZFSet.omega], z ∈ M := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl | rfl) <;> assumption
  have hA := B.transfer (belowF (bound 0) (bound 1) (bound 2) (bound 3) 4)
    (by decide) _ params (B.prod hQ hQ) (Below p m) (fun _ _ => Iff.rfl)
  have hT := B.transfer (twiceF (bound 0) (bound 1) (bound 2) (bound 3) 4)
    (by decide) _ params (B.prod hQ (B.prod hQ hQ)) (Twice p m) (fun _ _ => Iff.rfl)
  refine ⟨Q,hQ,memQ,_,hA,_,hT,?_,?_⟩
  · intro q r
    rw [mem_sep,and_iff_right (pair_mem_prod.mpr ⟨hcode q,hcode r⟩),below_iff plus times]
  · intro q r u
    have he := pair_mem_prod.mpr ⟨hcode q,pair_mem_prod.mpr ⟨hcode r,hcode u⟩⟩
    rw [mem_sep,and_iff_right he,twice_iff plus times]

end IU1082.Conventional

import IU891NullGraph
import IU891BudgetCell

/-! The order on §8.2.2 rational representatives reads as a comparison
    of native cross products on exactly the same natural ordinals. -/
open IU823FO (Model N S Real)
open IU.SmallTests (BorelSet NullBorel PositiveAt DisjointIn JoinSet)
open IU822Internal IU822Internal.DiagProb IU822Internal.Fair
open IU862.Native.Bridge
open IU821FO (pow pow_pos)
noncomputable section
namespace IU891.Timed.NullTransfer
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {X Y U O a b c d f s t r w x y μ ν : M.obj}
variable {n i j k l m : N M}
open IU862.Native.Arithmetic (times)
open IU822Internal.Budget (Num)

abbrev number (i : N M) : Num (native_zf M) := ⟨i.v,nat_iff.mpr i.ok⟩

theorem number_zero (M : Model.{u}) : number (0 : N M) = 0 :=
  Num.ext (zero_iff.mp (Num.is_zero (native_zf M))).symm

theorem number_one (M : Model.{u}) : number (1 : N M) = 1 := by
  apply Num.ext
  have e := succ_iff.mp (0 : Num (native_zf M)).is_next
  rw [zero_iff.mp (Num.is_zero (native_zf M))] at e
  exact e.symm

theorem number_pos (p : 0 < i) : 0 < number i :=
  Num.pos (fun e => e (0 : N M).v p)

theorem number_succ (i : N M) : number i + number 1 = number (S i) := by
  have e : IU823FO.plus i 1 = S i := by
    change IU823FO.plus i (S 0) = _
    rw [IU823FO.ps,IU823FO.p0]
  exact Num.ext (((add_iff i 1).mp (Num.adds (number i) (number 1))).trans
    (congrArg N.v e))

def price (i d : N M) (p : 0 < d) : Q (native_zf M) :=
  ⟨number i,number d,number_pos p⟩

def weight (j n : N M) := price j (pow n) (pow_pos n)

theorem weight_succ (j n : N M) :
    weight j n + weight 1 n ≤ weight (S j) n ∧
    weight (S j) n ≤ weight j n + weight 1 n := by
  have e := Q.add_same (number j) (number 1) (number_pos (pow_pos n))
  rw [number_succ] at e
  exact e

theorem weight_positive (n : N M) : 0 < weight 1 n :=
  (Q.pos_iff _).mpr (number_pos (IU823FO.next (0 : N M)))

theorem price_lt (i j n : N M) {l : N M} (p : 0 < l) :
    price i l p < weight j n ↔ times i (pow n) < times j l := by
  rw [← Q.ratio_iff]
  constructor
  · rintro ⟨a,b,u,v,e⟩
    rw [(mul_iff i (pow n)).mp u,(mul_iff j l).mp v] at e
    exact e
  · exact fun h => ⟨_,_,(mul_iff i (pow n)).mpr rfl,(mul_iff j l).mpr rfl,h⟩

theorem positive_below (ad : IU823FO.AD M) (hm : fairCoin μ)
    (b : BorelSet X (bits M) M.omega) (q : Q (native_zf M)) :
    PositiveAt μ X q.a.val q.b.val ↔ below X q := by
  rw [positive_iff]
  obtain ⟨v,hv,_⟩ := coin_exists (native_zf M) X
  have read := (entry ad hm b v).mpr hv
  constructor
  · rintro ⟨u,g,t⟩
    rw [Maximal.measure_unique hm.1 g read] at t
    exact (hv.read q).mp t
  · exact fun h => ⟨v,read,(hv.read q).mpr h⟩

def ExactMass (μ X : M.obj) (j n : N M) :=
  ∀ i l : N M, 0 < l → (PositiveAt μ X i.v l.v ↔ times i (pow n) < times j l)

theorem exact_iff (ad : IU823FO.AD M) (hm : fairCoin μ)
    (b : BorelSet X (bits M) M.omega) (j n : N M) :
    ExactMass μ X j n ↔ ∀ q : Q (native_zf M), below X q ↔ q < weight j n := by
  constructor
  · intro h q
    let i : N M := ⟨q.a.val,nat_iff.mp q.a.ok⟩
    let l : N M := ⟨q.b.val,nat_iff.mp q.b.ok⟩
    have p : 0 < l := by
      have t := q.pos
      change M.mem (0 : Num (native_zf M)).val q.b.val at t
      rw [zero_iff.mp (Num.is_zero (native_zf M))] at t
      exact t
    exact (positive_below ad hm b q).symm.trans ((h i l p).trans (price_lt i j n p).symm)
  · intro h i l p
    exact (positive_below ad hm b (price i l p)).trans
      ((h _).trans (price_lt i j n p))

end IU891.Timed.NullTransfer

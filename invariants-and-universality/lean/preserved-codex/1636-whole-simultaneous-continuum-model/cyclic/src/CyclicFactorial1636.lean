import CyclicSlices1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Cyclic
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}

structure Factorial (V : ZFCModel.{0}) where
  val : V.N → V.N
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {u : 𝒳 → V.N}, DN 𝒞 u → DN 𝒞 (fun t => val (u t))
  zero : val 0 = 1
  step : ∀ n, val n.next = val n * n.next

def lowN (V : ZFCModel.{0}) (x : V.obj) := N.read V (π₁ V x)
theorem lowD {u : 𝒳 → V.obj} (a : DF 𝒞 u) : DN 𝒞 (fun t => lowN V (u t)) :=
  DN.read (fieldDF V true a)

theorem factorial (V : ZFCModel.{0}) : Nonempty (Factorial V) := by
  let T (x) := V.ordered (topN V x).next.val (lowN V x * (topN V x).next).val
  obtain ⟨f,m,e⟩ := V.func (Multiplication.sq V V.omega) (Multiplication.sq V V.omega) T
    (DF.ordered (topD (DF.input V)).next ((lowD (DF.input V)).mul (topD (DF.input V)).next))
    (fun _ _ => pair_mem (N.nat _) (N.nat _))
  have z := pair_mem (0 : V.N).nat (1 : V.N).nat
  obtain ⟨r,a,b⟩ := V.iterate m z
  have h : V.ev r (0 : V.N).val = V.ordered (0 : V.N).val (1 : V.N).val :=
    (ev_map a (0 : V.N).nat).trans (map_at a b.1)
  have q (i : V.N) : V.ev r i.next.val = T (V.ev r i.val) := by
    rw [ev_map a i.next.nat,ev_map a i.nat]
    exact (V.run_eval m a b _ i.nat).trans
      ((ev_map m (a.2 _ i.nat).1).symm.trans (e _ (a.2 _ i.nat).1))
  have count (i : V.N) : topN V (V.ev r i.val) = i := by
    refine N.ind (P:=fun n => topN V (V.ev r n.val) = n) ?_ ?_ ?_ i
    · exact DP.eqN (topD ((DF.const _ r).ev (DN.read (DF.input V)))) (DN.read (DF.input V))
    · simp only [h,topN,π₀_pair,N.read_val]
    intro n ih
    rw [q]
    have k (x y : V.N) : topN V (V.ordered x.val y.val) = x := by simp [topN]
    unfold T
    rw [k,ih]
  refine ⟨fun n => lowN V (V.ev r n.val),fun d => lowD ((DF.const _ r).ev d),?_,?_⟩
  · simp only [h,lowN,π₁_pair,N.read_val]
  intro n
  rw [q]
  have k (x y : V.N) : lowN V (V.ordered x.val y.val) = y := by simp [lowN]
  unfold T
  rw [k,count]

namespace Factorial
variable (D : Factorial V)
theorem pos (i : V.N) : 0 < D.val i := by
  refine N.ind (P:=fun n => 0 < D.val n) (DP.ltN (DN.const _ _) (D.df (DN.read (DF.input V))))
    (by rw [D.zero];exact zero_lt_one) ?_ i
  intro n e
  rw [D.step]
  exact mul_pos e (N.pos (N.next_ne _))

theorem divides (p : 0 < i') : ∃ k, D.val i' = i'*k := by
  obtain ⟨i,rfl⟩ := i'.pred.resolve_left p.ne'
  exact ⟨D.val i,(D.step _).trans (mul_comm _ _)⟩
end Factorial

end Cyclic
end Interval
end IU1636.Relative

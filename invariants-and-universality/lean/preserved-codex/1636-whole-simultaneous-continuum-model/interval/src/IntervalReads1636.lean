import IntervalUnique1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}

namespace Equations
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v P' : V.obj}

theorem extend (z : V.mem o X) (b : Closed V K X μ) (h : V.Map v V.omega X)
    (c : Cmd V K n (V.ev p n)) (t : V.mem n V.omega) (s : Reads V K X o μ v r n p) :
    ∃ w, Reads V K X o μ v w (V.succ n) p := by
  obtain ⟨y,u,d⟩ := realizable b z h s.1 c
  obtain ⟨w,m,e⟩ := V.func (V.succ n) X (fun j => if j = n then y else V.ev r j)
    (branch (by cells1634) (DF.const _ _) (by cells1634)) (by
      intro i hi
      rcases (V.mem_succ _ _).mp hi with a|rfl
      · rw [ite_eq_right (show i ≠ n by rintro rfl;exact IU16410.not_self V _ a)]
        exact ev_mem s.1 a
      rw [ite_eq_left rfl]
      exact u)
  have f (i) (hi : V.mem i n) : V.ev r i = V.ev w i := by
    rw [e _ ((V.mem_succ _ _).mpr (.inl hi)),
      ite_eq_right (show i ≠ n by rintro rfl; exact IU16410.not_self V _ hi)]
  refine ⟨w,m,?_⟩
  intro i hi
  rcases (V.mem_succ _ _).mp hi with a|rfl
  · rw [←f _ a]
    exact step_same (s.2 _ a) fun j hj => f j (V.omega_ord.2.1 _ t _ a _ hj)
  rw [e _ hi,ite_eq_left rfl]
  exact step_same d f

theorem readsDP (m : Ternary V μ) (K X o v n p : V.obj) :
    DP (singleC V) (fun a => V.sub a n → ∃ r, Reads V K X o μ v r a p) := by
  unfold Reads Step
  cells1634
  apply m <;> cells1634

theorem total (m : Ternary V μ) (z : V.mem o X) (b : Closed V K X μ) (h : V.Map v V.omega X)
    (q : Valid V K n p) : ∃ r, Reads V K X o μ v r n p := by
  obtain ⟨A,a⟩ := V.defineSet V.omega _ (readsDP m K X o v n p)
  have j : V.inductiveSet A := by
    constructor
    · refine (a _).mpr ⟨V.laws.infinity.1.1,fun _ => ?_⟩
      obtain ⟨r,w,_⟩ := V.func V.empty X (fun _ => o) (DF.const _ _) (fun _ _ => z)
      exact ⟨r,w,fun _ t => (V.laws.empty_spec _ t).elim⟩
    intro i hi
    obtain ⟨t,d⟩ := (a i).mp hi
    refine (a _).mpr ⟨V.laws.infinity.1.2 _ t,fun s => ?_⟩
    obtain ⟨r,k⟩ := d (fun _ l => s _ ((V.mem_succ _ _).mpr (.inl l)))
    exact extend z b h (q.2.2 i (s _ ((V.mem_succ _ _).mpr (.inr rfl)))) t k
  exact ((a _).mp (V.laws.infinity.2 A j _ q.1)).2 (fun _ x => x)

end Equations
end Interval
end IU1636.Relative

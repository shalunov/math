import CyclicSubgroups1636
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

theorem factor_le (h : 0 < j') : i' ≤ i'*j' := by
  have t := mul_le_mul_of_nonneg_left (N.next_le_iff.mpr h) i'.nonneg
  exact le_trans (one_mul i').symm.le (by rw [mul_comm (1 : V.N)];exact t)

theorem factor_nonzero (h : 0 < i') (e : i' = j'*k') : 0 < j' ∧ 0 < k' := by
  exact ⟨N.pos (fun d => h.ne' (by rw [e,d,zero_mul])),
    N.pos (fun d => h.ne' (by rw [e,d,mul_zero]))⟩

theorem Periodic.bound (h : Periodic K' x' i') (u : 0 < j') (v : K' (power x' j')) :
    0 < i' ∧ i' ≤ j' := by
  obtain ⟨k,t⟩ := h.2 _ v
  have a := factor_nonzero u t
  exact ⟨a.1,(factor_le a.2).trans_eq t.symm⟩

theorem Periodic.one (h : Periodic K' x' i') (a : ¬K' x') (p : 0 < i') : 1 < i' := by
  refine lt_of_le_of_ne (N.next_le_iff.mpr p) ?_
  intro e
  have t := h.1
  rw [←e,first] at t
  exact a t

theorem maximum {P : V.N → Prop} (f : DP (singleC V) (fun t => P (N.read V t)))
    (a : ∃ i, P i) (b : ∀ i, P i → i ≤ j') : ∃ n, P n ∧ ∀ i, P i → i ≤ n := by
  let Q (n : V.N) := ∀ i, P i → i < n
  have d : DP (singleC V) (fun t => Q (N.read V t)) := by
    obtain ⟨U,u⟩ := V.defineSet V.omega _ f
    have s (i : V.N) : V.mem i.val U ↔ P i := by
      simpa only [N.read_val,and_iff_right i.nat] using u i.val
    have e : DP (singleC V) (fun t => ∀ i : V.N, V.mem i.val U → i < N.read V t) := by expo1636
    exact e.congr fun _ => forall_congr' fun i => imp_congr (s i) Iff.rfl
  obtain ⟨U,u⟩ := V.defineSet V.omega _ d
  have s (i : V.N) : V.mem i.val U ↔ Q i := by
    simpa only [N.read_val,and_iff_right i.nat] using u i.val
  have h : Q j'.next := fun i l => N.lt_next_iff.mpr (b i l)
  obtain ⟨z,g,l⟩ := V.laws.foundation U (nonempty_set ((s _).mpr h))
  let n := N.mk z ((u _).mp g).1
  have v := (s n).mp g
  have w : n ≠ 0 := by
    obtain ⟨i,t⟩ := a
    exact (lt_of_le_of_lt i.nonneg (v i t)).ne'
  obtain ⟨m,o⟩ := n.pred.resolve_left w
  rw [o] at v
  have j (i) (t : P i) : i ≤ m := N.lt_next_iff.mp (v _ t)
  refine ⟨m,?_,j⟩
  by_contra q
  have c : m < n := o.symm ▸ m.lt_next
  exact l _ c ((s _).mpr (fun i k => lt_of_le_of_ne (j _ k) (fun r => q (r ▸ k))))

theorem periodicDP (d : Definable K') {u : 𝒳 → Point G} {v : 𝒳 → V.N}
    (a : DG 𝒞 u) (b : DN 𝒞 v) : DP 𝒞 (fun t => Periodic K' (u t) (v t)) := by
  unfold Periodic
  apply DP.both (d (internal_power a b))
  apply DP.allN
  apply DP.imp (d (internal_power a.up (DN.read (DF.here _))))
  apply DP.exN
  exact DP.eqN (DN.read DF.here1) (b.up.up.mul (DN.read (DF.here _)))

theorem max_period (b : Group B') (s : Group K') (a : 0 < i')
    (u : ∀ x, B' x → K' (power x i')) :
    ∃ x d, B' x ∧ Periodic K' x d ∧ 0 < d ∧
      ∀ y n, B' y → Periodic K' y n → n ≤ d := by
  let P (d : V.N) := ∃ x, B' x ∧ Periodic K' x d
  have h : DP (singleC V) (fun t => P (N.read V t)) := by
    apply IU16410.DP.exG
    exact (b.1 (DG.read (DF.here _))).both
      (periodicDP s.1 (DG.read (DF.here _)) (DN.read DF.input1))
  obtain ⟨k,e⟩ := s.period 1
  obtain ⟨d,⟨x,c,r⟩,j⟩ := maximum h ⟨k,1,b.one,e⟩ (fun _ ⟨y,l,t⟩ => (t.bound a (u y l)).2)
  exact ⟨x,d,c,r,(r.bound a (u _ c)).1,fun y n w t => j n ⟨y,w,t⟩⟩

end Cyclic
end Interval
end IU1636.Relative

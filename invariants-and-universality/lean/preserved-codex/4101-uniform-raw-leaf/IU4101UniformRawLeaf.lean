import IU4101UniformRankEquations

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawNameCircuit IU4101BottomBoard IU4101RawCoordinates IU4101RawPayload
open IU4101NumericBorel IU4101CircuitExtension IU4101FiniteBasis IU4101SignedBasis
open IU4102.Native Classical
noncomputable section
namespace IU4101UniformRawLeaf
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 27000000
set_option maxRecDepth 11500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem coordinate_code (P : RawPlan M) {r : Γ → M.obj} {j k n m : Γ → N M}
    (dr : V A r) (dj : Num A j) (dk : Num A k) (dn : Num A n) (dm : Num A m) :
    IU823FO.D A (fun x => readCoord P (j x).v (r x) (k x).v (n x).v (m x).v) := by
  let s := fun t => match t with
    | 6 => fun x => (j x).v
    | 7 => r
    | 8 => fun x => (k x).v
    | 9 => fun x => (n x).v
    | 10 => fun x => (m x).v
    | 0 => fun _ => P.J
    | 1 => fun _ => P.S
    | 2 => fun _ => P.z
    | 3 => fun _ => P.u
    | 4 => fun _ => P.v
    | _ => fun _ => P.t
  have h (t : Nat) : V A (s t) := by
    rcases t with _|_|_|_|_|_|_|_|_|_|_|t <;>
      first | exact dj.v | exact dr | exact dk.v | exact dn.v | exact dm.v | exact V.const _
  exact (IU4101RawCoordinates.of_formula (coordinateReadF 0 1 2 3 4 5 6 7 8 9 10) h).congr
    (fun x => coordinateReadS (fun t => s t x) 0 1 2 3 4 5 6 7 8 9 10)

theorem coordinate_of_code (P : RawPlan M) {r : Γ → M.obj} {k n m : Γ → N M}
    (dr : V A r) (dk : Num A k) (dn : Num A n) (dm : Num A m) :
    Num A (fun x => coordOf P (r x) (k x) (n x) (m x)) := by
  unfold coordOf TraceP.Least
  apply Num.pick
  let j := Num.norm (V.last A)
  apply IU823FO.D.and (coordinate_code P dr.up j dk.up dn.up dm.up)
  apply IU823FO.D.allN
  let y := Num.norm (V.last A.up)
  exact (y.lt j.up).imp (coordinate_code P dr.up.up y dk.up.up dn.up.up dm.up.up).neg

def readRank (P : RawPlan M) (q : N M) := rank P.I (lo q)

def readLeaf (P : RawPlan M) (q : N M) :=
  coordOf P (readRank P q) (lo (hi q)) (lo (hi (hi q))) (hi (hi (hi q)))

theorem leaf_code (P : RawPlan M) : MapCode (readLeaf P) := by
  intro Γ A q dq
  exact coordinate_of_code P (rank_code (V.const P.I) dq.lo) dq.hi.lo dq.hi.hi.lo dq.hi.hi.hi

theorem physical_leaf (P : RawPlan M) {C R r D : M.obj} (basis : Refined P C R)
    {q : N M} (ir : IU4102.val P.I r (lo q).v) (dx : M.mem D P.X) :
    IU4102.row R (singleWord (positiveCode (readLeaf P q))).v D ↔
      RawTest D r (lo (hi q)).v (lo (hi (hi q))).v (hi (hi (hi q))).v := by
  have ra := (IU4103.typed P.index ir).1
  have ex : readRank P q = r := rank_spec P.one ir
  have h := (basis.single (readLeaf P q) D).1
  unfold readLeaf at h
  unfold readLeaf
  rw [ex] at h ⊢
  exact h.trans ((oldRow_test P (coord_of_read P ra (lo (hi q)) (lo (hi (hi q))) (hi (hi (hi q)))) D).trans
    (and_iff_right dx))

/-- Uniformly reads the original raw cylinder for each genuine indexed
    rank, including ranks beyond the model's internal naturals. The
    circuit wiring is the same on the entire actual ordinal numbering. -/
theorem all_raw_leaves (P : RawPlan M) {C R : M.obj} (basis : Refined P C R) :
    ∃ T : M.obj → N M → Prop, Presented R P.X T ∧
      ∀ D, M.mem D P.X → ∀ q : N M, ∀ r, IU4102.val P.I r (lo q).v →
        (T D q ↔ RawTest D r (lo (hi q)).v (lo (hi (hi q))).v (hi (hi (hi q))).v) := by
  let word (q : N M) := singleWord (negativeCode (readLeaf P q))
  let bad (q a : N M) := a = word q
  have db : NumRel bad := by
    intro Γ A q a dq da
    have c := leaf_code P dq
    exact da.eq ((Num.const (1 : N M)).tab ((c.cp (Num.const 1)).s.up))
  obtain ⟨K,ml,wf,eval⟩ := actual_negated_union_circuit R bad db
  let T (D : M.obj) (q : N M) := IU4102.row P.O (readLeaf P q).v D
  refine ⟨T,⟨M.empty,K,id,fun di => di,empty_matrix M,ml,wf,?_⟩,?_⟩
  · intro D dx
    obtain ⟨out,h,e⟩ := eval D
    refine ⟨out,h,fun q => (e q).trans ?_⟩
    have h₀ : (∃ a : N M, bad q a ∧ IU4102.row R a.v D) ↔ IU4102.row R (word q).v D :=
      ⟨fun ⟨a,h,e⟩ => h ▸ e,fun h => ⟨_,rfl,h⟩⟩
    rw [h₀]
    unfold word T
    rw [(basis.single (readLeaf P q) D).2,and_iff_right dx,not_not]
  · intro D dx q r ir
    exact ((basis.single (readLeaf P q) D).1).symm.trans (physical_leaf P basis ir dx)

end IU4101UniformRawLeaf

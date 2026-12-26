import HeadCategorySide

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}

def pick (s : HistFn) (x : Tape) (h : ℕ) :=
  least fun m => tag m = false ∧ Fits (after s h m) x

def walk (s : HistFn) (x : Tape) : HistFn :=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun _ h => after s h (pick s x h))

def record (s : HistFn) (x : Tape) (n : ℕ) :=
  tag (s (push (walk s x n) (pick s x (walk s x n))))

theorem codePick {s : HistFn} (hs : seqCode s ∈ M) {r : α → Tape}
    (hr : V T (fun a => IU1082.real (r a))) (hh : Num T y) :
    Num T (fun a => pick s (r a) (y a)) := by
  have m := Num.last T
  have v := (codeTag m).not.congr (q:=fun a => tag a.2 = false) fun _ => by simp
  have f := codeFits (codeAfter hs (hh.up (N Z)) m) (hr.up (N Z))
  exact codedLeast (p:=fun a l => tag l = false ∧ Fits (after s (y a) l) (r a)) (v.and f)

theorem codeWalk {s : HistFn} (hs : seqCode s ∈ M) {r : α → Tape}
    (hr : V T (fun a => IU1082.real (r a))) (hn : Num T x) :
    Num T (fun a => walk s (r a) (x a)) := by
  have h := Num.last (T.prod (N Z))
  have u := (hr.up (N Z)).up (N Z)
  exact Num.iter (s:=fun a _ k => after s k (pick s (r a) k)) hn (Num.const 0)
    (codeAfter hs h (codePick hs u h))

theorem codeRecord {s : HistFn} (hs : seqCode s ∈ M) {r : α → Tape}
    (hr : V T (fun a => IU1082.real (r a))) (hn : Num T x) :
    D T (fun a => record s (r a) (x a) = true) := by
  have h := codeWalk hs hr hn
  exact codeTag ((V.const hs).read (codePush h (codePick hs hr h)))

def Regular (s : HistFn) (t : Tape) := ∀ n, ∃ k, Need s n k t

theorem codeRegular {s : HistFn} (hs : seqCode s ∈ M) {r : α → Tape}
    (hr : V T (fun a => IU1082.real (r a))) : D T (fun a => Regular s (r a)) :=
  D.each (N Z) (D.some (N Z) (codeNeed hs ((Num.last T).up (N Z))
    (Num.last _) ((hr.up (N Z)).up (N Z))))

theorem read_classes {e : Numbering A} {a : Samples A} {f : Output A hS}
    {s : HistFn} (h : CatStrategy e a f s) {x : R M} (hx : Regular s x.val) :
    ∃ u : Listing Z, arr u = (fun i j => record s x.val (Nat.pair i j)) ∧
      listsFor a f (splitReal e x) u := by
  let H := walk s x.val
  let u := fun n => pick s x.val (H n)
  let v := fun n => s (push (H n) (u n))
  have rounds : Rounds H u v := ⟨rfl,fun _ => rfl⟩
  have hc : Num (N Z) H := codeWalk h.1 (V.const x.property) (x:=id) (V.self _)
  have good (n : ℕ) : Fits (H n) x.val := by
    induction n with
    | zero => change Fits 0 _; intro j hj; rw [width_zero] at hj; omega
    | succ n ih =>
      have p := least_spec (ready_of_need s _ hx (H n) false ih)
      exact p.2
  have eq := fits_run rounds good
  obtain ⟨r,t,hr,ht,hh⟩ := h.2 (run H) (codeRun hc) (rounds.followII (fun _ => rfl))
  have er : r = splitReal e x := by
    apply arr_inj
    rw [hr,split_spec]
    exact funext fun i => funext fun j => congrFun eq (Nat.pair (e.num i) j)
  refine ⟨t,?_,er ▸ hh⟩
  rw [ht]
  funext i j
  unfold answer
  rw [two_mul,rounds.second]
  rfl

theorem record_matches {e : Numbering A} {a : Samples A} {f : Output A hS}
    {s : HistFn} (h : CatStrategy e a f s) {x y : R M}
    (hx : Regular s x.val) (hy : Regular s y.val)
    (he : f (draw a (splitReal e x)) = f (draw a (splitReal e y))) :
    ∃ n, ∀ j, record s x.val (Nat.pair 0 j) = record s y.val (Nat.pair n j) := by
  obtain ⟨u,hu,fu⟩ := read_classes h (x:=x) hx
  obtain ⟨v,hv,fv⟩ := read_classes h (x:=y) hy
  have mem := (fu (u 0)).mp ⟨0,rfl⟩
  rw [he] at mem
  obtain ⟨n,hn⟩ := (fv _).mpr mem
  refine ⟨n,fun j => ?_⟩
  exact (congrFun (congrFun hu 0) j).symm.trans
    ((congrArg (fun r : R M => r.val j) hn.symm).trans (congrFun (congrFun hv n) j))

theorem record_identifies {e : Numbering A} {a : Samples A} {f : Output A hS}
    {s : HistFn} (h : CatStrategy e a f s) {x y : R M}
    (hx : Regular s x.val) (hy : Regular s y.val)
    (he : ∀ j, record s x.val (Nat.pair 0 j) = record s y.val (Nat.pair 0 j)) :
    f (draw a (splitReal e x)) = f (draw a (splitReal e y)) := by
  obtain ⟨u,hu,fu⟩ := read_classes h (x:=x) hx
  obtain ⟨v,hv,fv⟩ := read_classes h (x:=y) hy
  have eq : v 0 = u 0 := Subtype.ext (funext fun j =>
    (congrFun (congrFun hv 0) j).trans ((he j).symm.trans (congrFun (congrFun hu 0) j).symm))
  exact ((cell_iff _).mp ((fu (u 0)).mp ⟨0,rfl⟩)).symm.trans
    ((cell_iff _).mp ((fv (u 0)).mp ⟨0,eq⟩))

end InternalRHead

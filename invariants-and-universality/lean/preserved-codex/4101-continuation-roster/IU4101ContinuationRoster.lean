import IU4101ContinuationBlock
import IU4101ClosedShapeCode

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101PhysicalFreeze IU4101FreezeRoster IU4101FrozenAncestors
open IU4101SingleMatching IU4101SingleTreeDock IU4101FiniteTreeExtension IU4101TemporaryTreeCompletion
open IU4101ContinuationBlock IU4101ClosedShapeCode IU4101OrderedNumericWords IU4102.Native Classical
noncomputable section
namespace IU4101ContinuationRoster
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 140000000
set_option maxRecDepth 28000

def pathLen (Z : M.obj) (i : N M) := asN M (read M Z i.v)

theorem step_code (P : RawPlan M) (L W R X Y Z : M.obj)
    {c j w : Γ → N M} (dc : Num A c) (dj : Num A j) (dw : Num A w) :
    Num A (fun t => extend P L W (read M X (j t).v) (read M Y (j t).v) (w t)
      (ranked R (j t)) (c t) (pathLen Z (j t))) := by
  let dr := Num.norm ((V.const R).rd dj.v)
  let dx := (V.const X).rd dj.v
  let dy := (V.const Y).rd dj.v
  let dn := Num.norm ((V.const Z).rd dj.v)
  let k := Num.norm (V.last A)
  exact append_code dw (dn.tab (show FnV A (fun t i =>
    IU4101ContinuationBlock.pair P L W (read M X (j t).v) (read M Y (j t).v) (ranked R (j t)) (c t) i) from
    pair_code P L W dx.up dy.up dr.up dc.up k))

def run (P : RawPlan M) (L W R X Y Z : M.obj) (w c : N M) :=
  iter w (fun j t => extend P L W (read M X j.v) (read M Y j.v) t (ranked R j) c (pathLen Z j))

theorem run_code (P : RawPlan M) (L W R X Y Z : M.obj)
    {w c m : Γ → N M} (dw : Num A w) (dc : Num A c) (dm : Num A m) :
    Num A (fun t => run P L W R X Y Z (w t) (c t) (m t)) :=
  Num.iter (s:=fun t j u => extend P L W (read M X j.v) (read M Y j.v) u (ranked R j) (c t) (pathLen Z j))
    dw dm (step_code P L W R X Y Z dc.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem run_zero (P : RawPlan M) (L W R X Y Z : M.obj) (w c : N M) :
    run P L W R X Y Z w c 0 = w :=
  iter_zero _ (fun di dw => step_code P L W R X Y Z (Num.const c) di dw)

theorem run_succ (P : RawPlan M) (L W R X Y Z : M.obj) (w c j : N M) :
    run P L W R X Y Z w c (S j) =
      extend P L W (read M X j.v) (read M Y j.v) (run P L W R X Y Z w c j)
        (ranked R j) c (pathLen Z j) :=
  iter_succ _ (fun di dw => step_code P L W R X Y Z (Num.const c) di dw) _

def Added (P : RawPlan M) (L W R X Y Z : M.obj) (c m a b : N M) :=
  ∃ j k : N M, j < m ∧ k < pathLen Z j ∧
    slot P L W (ranked R j) (read M X j.v) (plus c k) = a ∧
    slot P L W (ranked R j) (read M Y j.v) (plus c k) = b

theorem added_code (P : RawPlan M) (L W R X Y Z : M.obj)
    {c m a b : Γ → N M} (dc : Num A c) (dm : Num A m) (da : Num A a) (db : Num A b) :
    IU823FO.D A (fun t => Added P L W R X Y Z (c t) (m t) (a t) (b t)) := by
  apply IU823FO.D.exN
  let j := Num.norm (V.last A)
  apply IU823FO.D.exN
  let k := Num.norm (V.last A.up)
  let rr := Num.norm ((V.const R).rd j.up.v)
  let x := (V.const X).rd j.up.v
  let y := (V.const Y).rd j.up.v
  let n := Num.norm ((V.const Z).rd j.up.v)
  let d := dc.up.up.add k
  exact (j.up.lt dm.up.up).and ((k.lt n).and
    (((slot_code P L W rr x d).eq da.up.up).and ((slot_code P L W rr y d).eq db.up.up)))

theorem run_membership (P : RawPlan M) (L W R X Y Z : M.obj) (w c m a b : N M) :
    Meets (run P L W R X Y Z w c m) a b ↔ Meets w a b ∨ Added P L W R X Y Z c m a b := by
  let Q (m : N M) := Meets (run P L W R X Y Z w c m) a b ↔ Meets w a b ∨ Added P L W R X Y Z c m a b
  have code : IU823FO.D (base M) (fun t => Q (asN M t)) := by
    let c' := Num.const (A:=base M) c
    let a' := Num.const (A:=base M) a
    let b' := Num.const (A:=base M) b
    let m := Num.norm (V.root M)
    exact (meets_code (run_code P L W R X Y Z (Num.const w) c' m) a' b').iff
      ((meets_code (Num.const w) a' b').or (added_code P L W R X Y Z c' m a' b'))
  apply IU823FO.D.ind (r:=Q) code _ _ m
  · unfold Q
    rw [run_zero]
    exact ⟨Or.inl,fun t => t.elim id (fun ⟨j,_,h,_⟩ => (lt0 j h).elim)⟩
  · intro i ih
    unfold Q at ih ⊢
    rw [run_succ,extend_read,ih]
    constructor
    · rintro ((o|⟨j,k,ji,kn,xa,ya⟩)|⟨k,kn,xa,ya⟩)
      · exact .inl o
      · exact .inr ⟨j,k,IU823FO.trans ji (next i),kn,xa,ya⟩
      · exact .inr ⟨i,k,next i,kn,xa,ya⟩
    · rintro (o|⟨j,k,ji,kn,xa,ya⟩)
      · exact .inl (.inl o)
      · rcases ltS.mp ji with rfl|lt
        · exact .inr ⟨k,kn,xa,ya⟩
        · exact .inl (.inr ⟨j,k,lt,kn,xa,ya⟩)

structure Roster (P : RawPlan M) (L W R X Y : M.obj) (w c n : N M) : Prop where
  ready : ∀ i : N M, i < n →
    active P (ranked R i) ∧ IU4102.lim (rank P.I (ranked R i)) ∧
    IU4103.maps (read M X i.v) M.omega M.omega ∧ IU4103.maps (read M Y i.v) M.omega M.omega
  earlier : ∀ i j : N M, i < n → j < c →
    Meets w (slot P L W (ranked R i) (read M X i.v) j) (slot P L W (ranked R i) (read M Y i.v) j)
  fresh : ∀ i j : N M, i < n → c ≤ j →
    ¬ SourceUsed w (slot P L W (ranked R i) (read M X i.v) j) ∧
    ¬ TargetUsed w (slot P L W (ranked R i) (read M Y i.v) j)
  disjoint : ∀ i j d e : N M, i < j → j < n → c ≤ d → c ≤ e →
    slot P L W (ranked R i) (read M X i.v) d ≠ slot P L W (ranked R j) (read M X j.v) e ∧
    slot P L W (ranked R i) (read M Y i.v) d ≠ slot P L W (ranked R j) (read M Y j.v) e

/-- Simultaneous actual post-cutoff matching of the whole internally
finite roster, for arbitrary internally finite requested lengths.
Each whole path block uses the current genuine physical completion;
no action or matched data for the newly requested paths is supplied
in the hypotheses. Cross-track separation is a literal slot test. -/
theorem actual_continuation_roster {P : RawPlan M} {L W U R X Y Z : M.obj}
    (trees : AddressTrees M.omega P.a L W) (act : TreeAction M.omega P.a L W U)
    {w c n : N M} (old : ClosedShape P L W w) (com : Completes P.a P.I U w)
    (rows : Roster P L W R X Y w c n) :
    let v := run P L W R X Y Z w c n
    ClosedShape P L W v ∧ ∃ V, TreeAction M.omega P.a L W V ∧ Completes P.a P.I V v := by
  obtain ⟨bank,back⟩ := bankSpace P.H M.omega P.a L W
  let F (m : N M) := m ≤ n → ClosedShape P L W (run P L W R X Y Z w c m) ∧
    ∃ V, M.mem V bank ∧ Completes P.a P.I V (run P L W R X Y Z w c m)
  have code : IU823FO.D (base M) (fun t => F (asN M t)) := by
    let m := Num.norm (V.root M)
    let rr := run_code P L W R X Y Z (Num.const w) (Num.const c) m
    apply IU823FO.D.imp (m.le (Num.const n))
    apply IU823FO.D.and (closed_shape_code P L W rr)
    apply IU823FO.D.ex
    exact ((V.last (base M)).mem (V.const bank)).and
      (completes_code (V.const P.a) (V.const P.I) (V.last (base M)) rr.up)
  have zero : F 0 := by
    intro _
    rw [run_zero]
    exact ⟨old,U,(back _).mpr act,com⟩
  have nextStep (m : N M) (im : F m) : F (S m) := by
    intro le
    have mn := tll (next m) le
    obtain ⟨sh,V,Vb,Vc⟩ := im (le_of_lt mn)
    obtain ⟨aa,li,gx,gy⟩ := rows.ready m mn
    let base := run P L W R X Y Z w c m
    have still (j : N M) (hj : j < c) :
        Meets base (slot P L W (ranked R m) (read M X m.v) j) (slot P L W (ranked R m) (read M Y m.v) j) :=
      (run_membership P L W R X Y Z w c m _ _).mpr (.inl (rows.earlier m j mn hj))
    have fresh (j : N M) (hj : c ≤ j) :
        ¬ SourceUsed base (slot P L W (ranked R m) (read M X m.v) j) ∧
        ¬ TargetUsed base (slot P L W (ranked R m) (read M Y m.v) j) := by
      constructor
      · rintro ⟨b,ab⟩
        rcases (run_membership P L W R X Y Z w c m _ _).mp ab with o|⟨i,k,im,_,e,_⟩
        · exact (rows.fresh m j mn hj).1 ⟨b,o⟩
        · exact (rows.disjoint i m (plus c k) j im mn (leP _ _) hj).1 e
      · rintro ⟨a,ab⟩
        rcases (run_membership P L W R X Y Z w c m _ _).mp ab with o|⟨i,k,im,_,_,e⟩
        · exact (rows.fresh m j mn hj).2 ⟨a,o⟩
        · exact (rows.disjoint i m (plus c k) j im mn (leP _ _) hj).2 e
    obtain ⟨cv,A,aa',co⟩ := actual_continuation_block trees ((back V).mp Vb) sh Vc aa li gx gy
      still fresh (pathLen Z m)
    rw [run_succ]
    exact ⟨cv,A,(back _).mpr aa',co⟩
  obtain ⟨f,V,Vb,cV⟩ := IU823FO.D.ind (r:=F) code zero nextStep n (refl n)
  exact ⟨f,V,(back _).mp Vb,cV⟩

end IU4101ContinuationRoster

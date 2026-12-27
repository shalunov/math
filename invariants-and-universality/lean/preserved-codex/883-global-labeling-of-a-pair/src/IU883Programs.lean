import IU883PrefixDock
open IU16410 IU823FO IU823FO.Machine IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
universe u
namespace IU883.Global
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {a b : Γ → Real M} {f g : Γ → M.obj}
variable {x y z w : Real M} {p n m r s t : N M} {F G : M.obj}

/-- Natural-number indices pack the program word and the output register.
Every row must actually run, including every least search on every argument. -/
def Run (x : Real M) (p : N M) (F : M.obj) :=
  hi p < lo (lo p) ∧
  (∀ i, i < lo (lo p) → Graph (entry M F i) (read M F i.v) ∧
    Row (bit x) F i (look (lo p) i) (entry M F i)) ∧
  ∀ j, bool (entry M F (hi p) j) = entry M F (hi p) j

def Total (x : Real M) (p : N M) := ∃ F, Run x p F
def Out (x : Real M) (p : N M) (y : Real M) :=
  ∃ F, Run x p F ∧ entry M F (hi p) = bit y

set_option maxHeartbeats 8000000 in
theorem row_def (h : RV A a) (v : V A f) (e : Num A i) (u : Num A j) :
    D A (fun t => Row (bit (a t)) (f t) (i t) (j t) (entry M (f t) (i t))) := by
  obtain ⟨B,d,r⟩ := h.bit.repr
  change D A (fun t => Row ((fun t => bit (a t)) t) (f t) (i t) (j t) (entry M (f t) (i t)))
  rw [r]
  unfold Row entry
  fx

theorem run_d (h : RV A a) (p' : Num A i) (v : V A f) :
    D A (fun t => Run (a t) (i t) (f t)) := by
  apply D.and (p'.hi.lt p'.lo.lo)
  have n' := Num.norm (V.last A)
  apply D.and
  · apply D.allN
    exact (n'.lt p'.lo.lo.up).imp ((D.graph (dEntry v.up n') (v.up.rd n'.v)).and
      (row_def h.up v.up n' (p'.lo.up.look n')))
  · apply D.allN
    have r := (dEntry v.up p'.hi.up).call n'
    exact r.bool.eq r

theorem total_d (h : RV A a) (q : Num A i) :
    D A (fun t => Total (a t) (i t)) := D.ex (run_d h.up q.up (V.last _))

theorem out_d (h : RV A a) (q : Num A i) (e : RV A b) :
    D A (fun t => Out (a t) (i t) (b t)) := by
  apply D.ex
  exact (run_d h.up q.up (V.last _)).and (fnEq (dEntry (V.last _) q.hi.up) e.up.bit)

theorem out_gives (h : Out x p y) : Gives x y p := by
  obtain ⟨F,⟨d,e,_⟩,u⟩ := h
  exact ⟨F,⟨d,fun i l _ k => row_step (e i l).2 k⟩,u⟩

theorem unique_out (h : Out x p y) (e : Out x p z) : y = z :=
  gives_unique (out_gives h) (out_gives e)

/-- The output graph is obtained by unique comprehension. Only its
restriction to Total is used when evaluating a program. -/
def result (x : Real M) (p : N M) := view M
  (pick M.empty fun v => ∃ y : Real M, v = y.v ∧ Out x p y)

theorem result_v (h : RV A a) (q : Num A i) :
    RV A (fun t => result (a t) (i t)) := by
  apply RV.view
  apply V.pick (r:=fun t v => ∃ y : Real M, v = y.v ∧ Out (a t) (i t) y) (V.const _)
  apply D.exR
  have y' := RV.view (V.last A.up)
  exact ((V.last _).up.eq y'.v).and (out_d h.up.up q.up.up y')

theorem output_eq (h : Out x p y) : result x p = y := by
  unfold result
  have e := pick_spec (b:=M.empty) (p:=fun v => ∃ z : Real M, v = z.v ∧ Out x p z)
    (y:=y.v) ⟨_,rfl,h⟩ (by
      rintro v ⟨z,rfl,k⟩
      exact congrArg Real.v (unique_out k h))
  rw [e,view_eq]

theorem out_run (h : Run x p F) : entry M F (hi p) = bit (result x p) := by
  have a : Inside (entry M F (hi p)) := ⟨_,(h.2.1 _ h.1).1⟩
  have b : entry M F (hi p) = bit (tape (entry M F (hi p))) :=
    funext fun i => ((a.bit_tape i).trans (h.2.2 i)).symm
  rw [output_eq (x:=x) (p:=p) (y:=tape (entry M F (hi p))) ⟨F,h,b⟩]
  exact b

theorem output (h : Total x p) : Out x p (result x p) :=
  let ⟨F,r⟩ := h
  ⟨F,r,out_run r⟩

theorem out_le (h : Out x p y) : TLe y x := by
  obtain ⟨F,⟨l,e,_⟩,r⟩ := h
  obtain ⟨P,t⟩ := seq_exists M (f:=fun i => (look (lo p) i).v) (by fw)
  have run : Execution (bit x) (lo (lo p)) P F := by
    intro i hi
    rw [val,t,asN_v]; exact e i hi
  obtain ⟨W,d⟩ := past_exists M F (lo (lo p))
  apply (finite_execution (bitIn x)).mpr
  refine ⟨F,_,W,Machine.decode run,d,_,(d _).mpr ⟨_,l,rfl⟩,?_⟩
  rw [← r]; exact (e _ l).1

theorem enumerates (x y : Real M) : TLe y x ↔ ∃ p, Out x p y := by
  refine ⟨?_,fun ⟨_,h⟩ => out_le h⟩
  intro h
  obtain ⟨_,n,k,P,F,_,l,_,t,e⟩ := (degree_order_iff y x).mp h
  refine ⟨cp (tab n (val M P)) k, F,?_,by rw [hi_cp,e]⟩
  unfold Run
  rw [hi_cp,lo_cp,lo_tab]
  refine ⟨l,fun i hi => ?_,fun j => ?_⟩
  · rw [look_tab (fnVal M P) hi]; exact t i hi
  · rw [← e,bit_bool]

end IU883.Global

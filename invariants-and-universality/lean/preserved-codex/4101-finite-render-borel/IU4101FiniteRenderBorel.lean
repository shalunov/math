import IU4101NumericBorel

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101NumericBorel IU4101CircuitExtension IU4101TwoSortStage Classical
noncomputable section
namespace IU4101FiniteRenderBorel
universe u
variable {M : Model.{u}} {R X : M.obj}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 70000000
set_option maxRecDepth 17000

def Internal (f : M.obj → N M → N M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {D : Γ → M.obj} {q : Γ → N M},
    V A D → Num A q → Num A (fun a => f (D a) (q a))

def Graph (R X : M.obj) (f : M.obj → N M → N M) :=
  Presented R X (fun D q => hi q = f D (lo q))

theorem static (P : RawPlan M) {C : M.obj} (basis : Refined P C R)
    {f : N M → N M} (df : MapCode f) : Graph R P.X (fun _ => f) :=
  Presented.static P basis (fun q => q.hi.eq (df q.lo))

theorem Graph.pull {f : M.obj → N M → N M} (r : Graph R X f)
    {g : N M → N M} (dg : MapCode g) : Graph R X (fun D q => f D (g q)) := by
  let e (q : N M) := cp (g (lo q)) (hi q)
  have code : MapCode e := fun d => (dg d.lo).cp d.hi
  exact (Presented.pull r code).congr (fun _ _ _ => by simp only [e,lo_cp,hi_cp])

theorem Graph.after {f : M.obj → N M → N M} (gf : Graph R X f)
    {g : M.obj → N M → N M} (gg : Graph R X g) :
    Graph R X (fun D q => g D (f D q)) := by
  let a (t : N M) := cp (lo (lo t)) (hi t)
  let b (t : N M) := cp (hi t) (hi (lo t))
  have ac : MapCode a := fun d => d.lo.lo.cp d.hi
  have bc : MapCode b := fun d => d.hi.cp d.lo.hi
  have eq := (Presented.pull gf ac).and (Presented.pull gg bc)
  let some := eq.exists_where (Rel:=fun q t => lo t = q) (fun q t => t.lo.eq q)
  refine some.congr (fun D _ q => ?_)
  simp only [a,b,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,h,e,k⟩
    rw [h] at e k
    rwa [e] at k
  · intro h
    exact ⟨cp q (f D (lo q)),lo_cp _ _,by simp only [lo_cp,hi_cp],by simpa only [lo_cp,hi_cp] using h⟩

theorem Graph.pair (P : RawPlan M) {C : M.obj} (basis : Refined P C R)
    {f g : M.obj → N M → N M} (gf : Graph R P.X f) (gg : Graph R P.X g) :
    Graph R P.X (fun D q => cp (f D q) (g D q)) := by
  let left (q : N M) := cp (lo q) (lo (hi q))
  let right (q : N M) := cp (lo q) (hi (hi q))
  let unique : Presented R P.X (fun _ q => hi q = cp (lo (hi q)) (hi (hi q))) :=
    Presented.static P basis (fun d => d.hi.eq (d.hi.lo.cp d.hi.hi))
  refine (unique.and ((Presented.pull gf (f:=left) (fun d => d.lo.cp d.hi.lo)).and
    (Presented.pull gg (f:=right) (fun d => d.lo.cp d.hi.hi)))).congr (fun x _ q => ?_)
  simp only [left,right,lo_cp,hi_cp]
  exact ⟨fun ⟨e,a,b⟩ => e.trans (congrArg₂' cp a b),fun e => by
    rw [e]
    simp only [lo_cp,hi_cp,and_self]⟩
where
  congrArg₂' (f : N M → N M → N M) {a b c d : N M} (ab : a = b) (cd : c = d) :
      f a c = f b d := by rw [ab,cd]

theorem Graph.ite (P : RawPlan M)
    {g : M.obj → N M → Prop} (cg : Presented R P.X g) {f h : M.obj → N M → N M}
    (fG : Graph R P.X f) (hG : Graph R P.X h) :
    Graph R P.X (fun D q => if g D q then f D q else h D q) := by
  let p := cg.pull (f:=lo) (fun d => d.lo)
  exact ((p.and fG).or (p.neg.and hG)).congr (fun D _ q => by
    by_cases g D (lo q) <;> simp_all)

def traceStep (f : M.obj → N M → N M) (D : M.obj) (x i v : N M) :=
  f D (cp x (cp i v))

theorem step_code {f : M.obj → N M → N M} (df : Internal f) (D : M.obj) (x : N M) :
    Step (traceStep f D x) :=
  fun i v => df (V.const D) ((Num.const x).cp (i.cp v))

def run (b n : N M → N M) (f : M.obj → N M → N M) (D : M.obj) (x : N M) :=
  iter (b x) (traceStep f D x) (n x)

def witness (b n : N M → N M) (f : M.obj → N M → N M) (D : M.obj) (q w : N M) :=
  (lo w = S (n (lo q)) ∧ look w 0 = b (lo q) ∧ look w (n (lo q)) = hi q) ∧
    ∀ i : N M, i < n (lo q) → look w (S i) = traceStep f D (lo q) i (look w i)

theorem witness_correct {f : M.obj → N M → N M} (df : Internal f) (b n : N M → N M)
    (D : M.obj) (q : N M) : (∃ w : N M, witness b n f D q w) ↔ hi q = run b n f D (lo q) := by
  let x := lo q
  let m := n x
  let s := traceStep f D x
  have sc : Step s := step_code df D x
  constructor
  · rintro ⟨w,⟨_len,begin,ends⟩,lk⟩
    let F (j : N M) := j ≤ m → look w j = iter (b x) s j
    have fc : IU823FO.D (base M) (fun x => F (asN M x)) := by
      let j := Num.norm (V.root M)
      have dc : Num (base M) (fun t => iter (b x) s (asN M t)) :=
        Num.iter (s:=fun _ i v => s i v) (Num.const (b x)) j
          (step_code df D x (Num.norm (V.last (base M))).up (Num.norm (V.last (base M).up)))
      exact (j.le (Num.const m)).imp (((Num.const w).look j).eq dc)
    have e := IU823FO.D.ind (r:=F) fc (by
      intro _
      rw [iter_zero _ sc]
      exact begin) (by
      intro i ih t
      have iM : i < m := t.elim (fun e => e ▸ next i) (fun h => IU823FO.trans (next _) h)
      rw [lk i iM,ih (le_of_lt iM),iter_succ _ sc]) m (.inl rfl)
    exact ends.symm.trans e
  · intro e
    obtain ⟨t,ht⟩ := trace_exists (b x) sc m
    let w := tab (S m) (val M t)
    have rd (j : N M) (h : j < S m) : look w j = val M t j :=
      look_tab (a:=val M t) (graph_exists (Num.val (V.const t) (Num.norm (V.root M)))) h
    have z : (0 : N M) < S m := ltS.mpr (zero_le m)
    refine ⟨w,⟨lo_tab _ _ ,(rd 0 z).trans ht.1,(rd m (next _)).trans (ht.unique.symm.trans e.symm)⟩,?_⟩
    intro i iM
    have ii : S i < S m := ltS.mpr (succLe iM)
    rw [rd _ ii,rd i (IU823FO.trans iM (next _)),ht.2 i iM]
where
  zero_le (m : N M) : (0 : N M) ≤ m := (total 0 m).resolve_right (lt0 _)
  succLe {i m : N M} (h : i < m) : S i ≤ m := by
    have first : ∀ k : N M, (∀ j : N M, j < k → S j ≤ k) := by
      let F (k : N M) := ∀ j : N M, j < k → S j ≤ k
      have c : IU823FO.D (base M) (fun x => F (asN M x)) := by
        apply IU823FO.D.allN
        let j := Num.norm (V.last (base M))
        let k := (Num.norm (V.root M)).up
        exact (j.lt k).imp (j.s.le k)
      apply IU823FO.D.ind (r:=F) c _ _
      · intro j h
        exact (lt0 j h).elim
      · intro k ih j h
        rcases ltS.mp h with e|e
        · exact .inl (congrArg S e)
        · exact le_of_lt (ltS.mpr (ih j e))
    exact first m i h

/-- Exact Borel graph of an internally finite iterate, via a coded
    native natural trace and one uniform universally checked recurrence. -/
theorem graph_iter (P : RawPlan M) {C : M.obj} (basis : Refined P C R)
    {b n : N M → N M} (db : MapCode b) (dn : MapCode n)
    {f : M.obj → N M → N M} (df : Internal f) (fg : Graph R P.X f) :
    Graph R P.X (run b n f) := by
  let inp (z : N M) := cp (cp (lo (lo (lo z))) (cp (hi z) (look (hi (lo z)) (hi z))))
    (look (hi (lo z)) (S (hi z)))
  have ic : MapCode inp := fun d =>
    (d.lo.lo.lo.cp (d.hi.cp (d.lo.hi.look d.hi))).cp (d.lo.hi.look d.hi.s)
  let childGraph := Presented.pull fg ic
  let rel (z p : N M) := lo p = z ∧ hi p < n (lo (lo z))
  have rc : NumRel rel := fun dz dp => (dp.lo.eq dz).and (dp.hi.lt (dn dz.lo.lo))
  let every := childGraph.all_where rc
  let bounds (z : N M) := lo (hi z) = S (n (lo (lo z))) ∧
    look (hi z) 0 = b (lo (lo z)) ∧ look (hi z) (n (lo (lo z))) = hi (lo z)
  have bc : TestCode bounds := fun d =>
    (d.hi.lo.eq (dn d.lo.lo).s).and
      (((d.hi.look (Num.const 0)).eq (db d.lo.lo)).and
        ((d.hi.look (dn d.lo.lo)).eq d.lo.hi))
  have r : Presented R P.X (fun D z => witness b n f D (lo z) (hi z)) := by
    refine ((Presented.static P basis bc).and every).congr (fun D _ z => ?_)
    simp only [bounds,witness]
    apply and_congr_right
    intro _
    change (∀ p, rel z p → hi (inp p) = f D (lo (inp p))) ↔ _
    constructor
    · intro g i l
      have a := g (cp z i) ⟨lo_cp _ _,by simpa only [hi_cp] using l⟩
      simpa only [inp,traceStep,lo_cp,hi_cp] using a
    · rintro g p ⟨e,l⟩
      simpa only [inp,traceStep,e,lo_cp,hi_cp] using g (hi p) l
  refine (r.exists_where (Rel:=fun q z => lo z = q) (fun d z => z.lo.eq d)).congr (fun D _ q => ?_)
  apply Iff.trans _ (witness_correct df b n D q)
  exact ⟨fun ⟨z,e,h⟩ => ⟨hi z,e ▸ h⟩,fun ⟨w,h⟩ => ⟨cp q w,lo_cp _ _,by simpa only [lo_cp,hi_cp] using h⟩⟩

end IU4101FiniteRenderBorel

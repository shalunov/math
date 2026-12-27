import IU4101NumericBorel

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101NumericBorel IU4101CircuitExtension Classical
noncomputable section
namespace IU4101NumericBorelTrace
universe u
variable {M : Model.{u}} {R X : M.obj}
set_option maxHeartbeats 25000000
set_option maxRecDepth 9800
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def Smaller (p q : N M) := lo p = lo q ∧ hi q < hi p

theorem smaller_code : NumRel (M:=M) Smaller :=
  fun a b => (a.lo.eq b.lo).and (b.hi.lt a.hi)

theorem least {P : M.obj → N M → Prop} (h : Presented R X P) :
    Presented R X (fun x q => TraceP.Least (fun a => P x (cp (lo q) a)) (hi q)) := by
  refine (h.and (h.no_witness smaller_code)).congr (fun x _ q => ?_)
  constructor
  · rintro ⟨has,no⟩
    refine ⟨?_,fun a a0 f => no ⟨cp (lo q) a,by simp [Smaller,a0],f⟩⟩
    change P x (cp (lo q) (hi q))
    rwa [IU4101DenseMixed.pair_split]
  · rintro ⟨has,none⟩
    refine ⟨?_,fun ⟨j,⟨e,l⟩,v⟩ => none (hi j) l ?_⟩
    · rwa [IU4101DenseMixed.pair_split] at has
    · change P x (cp (lo q) (hi j))
      rwa [e,IU4101DenseMixed.pair_split]

def sequenceIndex (p i seed next : N M) := cp p (cp i (cp seed next))

def TraceRows (a b : N M) :=
  let p := lo a
  let n := lo (hi a)
  let t := hi (hi (hi a))
  ∃ i : N M, i < n ∧ b = sequenceIndex p i (look t i) (look t (S i))

theorem trace_rows_code : NumRel (M:=M) TraceRows := by
  intro Γ A a b da db
  apply IU823FO.D.exN
  let i := Num.norm (V.last A)
  let t := da.up.hi.hi.hi
  exact (i.lt da.up.hi.lo).and (db.up.eq (da.up.lo.cp (i.cp ((t.look i).cp (t.look i.s)))))

def Layout (a : N M) :=
  let n := lo (hi a)
  let k := lo (hi (hi a))
  let t := hi (hi (hi a))
  lo t = S n ∧ look t n = k

def Trace (I L : M.obj → N M → Prop) (x : M.obj) (p n k t : N M) :=
  (lo t = S n ∧ look t n = k) ∧ I x (cp p (look t 0)) ∧
  ∀ i : N M, i < n → L x (sequenceIndex p i (look t i) (look t (S i)))

theorem trace_presented (P : RawPlan M) {C R : M.obj} (basis : Refined P C R)
    {I L : M.obj → N M → Prop} (s : Presented R P.X I) (l : Presented R P.X L) :
    Presented R P.X (fun x a => Trace I L x (lo a) (lo (hi a)) (lo (hi (hi a))) (hi (hi (hi a)))) := by
  let F (i : N M) := cp (lo i) (look (hi (hi (hi i))) 0)
  have b := s.pull (f:=F) (fun d => d.lo.cp (d.hi.hi.hi.look (Num.const 0)))
  have lay := Presented.static P basis (B:=Layout) (fun d =>
    (d.hi.hi.hi.lo.eq d.hi.lo.s).and ((d.hi.hi.hi.look d.hi.lo).eq d.hi.hi.lo))
  refine (lay.and (b.and (l.all_where trace_rows_code))).congr (fun x _ a => ?_)
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  constructor
  · intro h i ih
    exact h _ ⟨i,ih,rfl⟩
  · intro h j w
    obtain ⟨i,ih,eq⟩ := w
    exact eq.symm ▸ h i ih

def SamePrefix (a b : N M) :=
  lo a = lo b ∧ lo (hi a) = lo (hi b) ∧ hi (hi a) = lo (hi (hi b))

theorem same_prefix_code : NumRel (M:=M) SamePrefix :=
  fun a b => (a.lo.eq b.lo).and ((a.hi.lo.eq b.hi.lo).and (a.hi.hi.eq b.hi.hi.lo))

theorem trace_projection (P : RawPlan M) {C R : M.obj} (basis : Refined P C R)
    {I L : M.obj → N M → Prop} (s : Presented R P.X I) (l : Presented R P.X L) :
    Presented R P.X (fun x a => ∃ t, Trace I L x (lo a) (lo (hi a)) (hi (hi a)) t) := by
  refine ((trace_presented P basis s l).exists_where same_prefix_code).congr (fun x _ a => ?_)
  constructor
  · rintro ⟨b,⟨p,n,k⟩,q⟩
    exact ⟨hi (hi (hi b)),by rwa [p,n,k]⟩
  · rintro ⟨t,h⟩
    refine ⟨cp (lo a) (cp (lo (hi a)) (cp (hi (hi a)) t)),?_,?_⟩
    · simp [SamePrefix]
    · simpa using h

/-- Actual internal finite arithmetic traces, including nonstandard
    lengths, are exactly the corresponding deterministic computations. -/
theorem trace_correct {I L : M.obj → N M → Prop} (x : M.obj) (p n k seed : N M)
    (f : N M → N M → N M) (df : Step f)
    (start : ∀ j, I x (cp p j) ↔ j = seed)
    (step : ∀ i a b, L x (sequenceIndex p i a b) ↔ b = f i a) :
    (∃ t, Trace I L x p n k t) ↔ k = iter seed f n := by
  constructor
  · rintro ⟨t,⟨length,last⟩,ini,ok⟩
    have eq (i : N M) : i ≤ n → look t i = iter seed f i := by
      apply IU823FO.D.ind (r:=fun i => i ≤ n → look t i = iter seed f i) _ _ _ i
      · let a := Num.norm (V.root M)
        exact (a.le (Num.const n)).imp (((Num.const t).look a).eq
          (Num.iter (Num.const seed) a (df (Num.norm (V.last (base M))).up (Num.norm (V.last (base M).up)))))
      · intro _
        rw [iter_zero _ df]
        exact (start _).mp ini
      · intro j hj jh
        have jn : j < n := Sle.mp jh
        rw [iter_succ _ df,←hj (le_of_lt jn)]
        exact (step _ _ _).mp (ok j jn)
    exact last.symm.trans (eq n (IU823FO.refl n))
  · intro eq
    let g := Num.norm (V.root M)
    have hi : Inside (iter seed f) :=
      graph_exists (Num.iter (Num.const seed) g (df (Num.norm (V.last (base M))).up (Num.norm (V.last (base M).up))))
    let t := tab (S n) (iter seed f)
    have tlength : lo t = S n := lo_tab _ _
    have reads (i : N M) (h : i ≤ n) : look t i = iter seed f i :=
      look_tab hi (ltS.mpr h)
    refine ⟨t,⟨tlength,(reads n (IU823FO.refl n)).trans eq.symm⟩,?_,?_⟩
    · rw [reads _ (zle n),iter_zero _ df]
      exact (start _).mpr rfl
    · intro i ih
      rw [reads _ (le_of_lt ih),reads _ (Sle.mpr ih),iter_succ _ df]
      exact (step _ _ _).mpr rfl

end IU4101NumericBorelTrace

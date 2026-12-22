module
public import GenericFrontier14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
open Pair14 EAC.ResultI.Count.HP.Uniform.SurfaceSigns
variable {I J:Type} [Fintype I] [Fintype J]
def orient (d:Bool) (t:ℝ) := if d then t else -t
def strictRows (F:J→ℝ×ℝ→ℝ) (d:J→Bool) (v:J→ℝ×ℝ) (z:ℝ×ℝ) :=
  ∀j,0<orient (d j) (F j z-((v j).1+(v j).2*z.2))
def weakRows (F:J→ℝ×ℝ→ℝ) (d:J→Bool) (v:J→ℝ×ℝ) (z:ℝ×ℝ) :=
  ∀j,0≤orient (d j) (F j z-((v j).1+(v j).2*z.2))
theorem row_cont (F:J→ℝ×ℝ→ℝ) (h:∀j,Continuous (F j)) (d:J→Bool) (x:ℝ) (j:J) :
    Continuous (fun w:(J→ℝ×ℝ)×ℝ=>orient (d j) (F j (x,w.2)-((w.1 j).1+(w.1 j).2*w.2))) := by
  have ev : Continuous (fun w:(J→ℝ×ℝ)×ℝ=>w.1 j) := (continuous_apply j).comp continuous_fst
  have rest : Continuous (fun w:(J→ℝ×ℝ)×ℝ=>F j (x,w.2)-((w.1 j).1+(w.1 j).2*w.2)) :=((h j).comp (continuous_const.prodMk continuous_snd)).sub (ev.fst.add (ev.snd.mul continuous_snd))
  cases hd:d j
  · simpa only [orient,hd,Bool.false_eq_true,ite_false,Pi.neg_def] using rest.neg
  simpa only [orient,hd,ite_true] using rest
theorem stable_sample (F:J→ℝ×ℝ→ℝ) (h:∀j,Continuous (F j)) (d:J→Bool) (v₀:J→ℝ×ℝ) (R:ℝ)
    (A:Set ℝ) (s:Finset ℝ)
    (yes:∀x∈s,x∈A→∃t∈Icc (-R) R,strictRows F d v₀ (x,t))
    (no:∀x∈s,x∉A→∀t∈Icc (-R) R,¬weakRows F d v₀ (x,t)) :
    ∀ᶠv in 𝓝 v₀,∀x∈s,x∈A ↔ ∃t∈Icc (-R) R,strictRows F d v (x,t) := by
  classical
  apply (eventually_all_finset s).mpr;intro x hx
  by_cases hit:x∈A
  · obtain ⟨t,ht,good⟩:=yes x hx hit
    have loc (j:J) : ∀ᶠv in 𝓝 v₀,0<orient (d j) (F j (x,t)-((v j).1+(v j).2*t)) := by
      have c:Continuous (fun v:J→ℝ×ℝ=>orient (d j) (F j (x,t)-((v j).1+(v j).2*t))) :=
        (row_cont F h d x j).comp (continuous_id.prodMk continuous_const)
      exact continuousAt_const.eventually_lt c.continuousAt (good j)
    exact (eventually_all.mpr loc).mono fun v r=>iff_of_true hit ⟨t,ht,r⟩
  have c : IsClosed {w:(J→ℝ×ℝ)×ℝ|weakRows F d w.1 (x,w.2)} := by
    simpa only [weakRows,Set.ofPred_forall] using (isClosed_iInter (f:=fun j=>{w:(J→ℝ×ℝ)×ℝ|0≤orient (d j) (F j (x,w.2)-((w.1 j).1+(w.1 j).2*w.2))})
      (fun j=>isClosed_le continuous_const (row_cont F h d x j)))
  have ev := isCompact_Icc (a:=-R) (b:=R) |>.eventually_forall_of_forall_eventually
    (P:=fun v t=>¬weakRows F d v (x,t)) (fun t ht=>c.isOpen_compl.mem_nhds (no x hx hit t ht))
  exact ev.mono fun v hv=>iff_of_false hit (fun ⟨t,ht,g⟩=>hv t ht (fun j=>(g j).le))
def Copies (I J:Type) := J ⊕ (Bool×I)
instance : Fintype (Copies I J) := by unfold Copies;infer_instance
def positive (d:J→Bool) : Copies I J→Bool := Sum.elim d Prod.fst
def mergeF (G:J→ℝ×ℝ→ℝ) (E:I→ℝ×ℝ→ℝ) : Copies I J→ℝ×ℝ→ℝ := Sum.elim G (fun i=>E i.2)
def home (d:J→Bool) (m eps:ℝ) : Copies I J→ℝ×ℝ :=
  Sum.elim (fun j=>(orient (d j) m,0)) (fun i=>(if i.1 then -eps else eps,0))
theorem prepared_sample (G:J→ℝ×ℝ→ℝ) (E:I→ℝ×ℝ→ℝ) (gc:∀j,Continuous (G j)) (ec:∀i,Continuous (E i))
    (d:J→Bool) (s:Finset ℝ) :
    ∃R:ℝ,0<R ∧ ∃v₀:Copies I J→ℝ×ℝ,∀ᶠv in 𝓝 v₀,∀x∈s,x∈hard (fun j z=>orient (d j) (G j z)) E ↔
      ∃t∈Icc (-R) R,strictRows (mergeF G E) (positive d) v (x,t) := by
  let H := fun j z=>orient (d j) (G j z)
  have hc(j:J):Continuous (H j) := by
    cases dd:d j
    · simpa only [H,orient,dd,Bool.false_eq_true,ite_false,Pi.neg_def] using (gc j).neg
    simpa only [H,orient,dd,ite_true] using gc j
  obtain ⟨R,m,eps,hR,hm,he,yes,no⟩:=finite_thicken H E hc ec s
  refine ⟨R,hR,home d m eps,stable_sample _ (by rintro (j|⟨_,i⟩) <;> first | exact gc _ | exact ec _) _ _ _ _ _ ?_ ?_⟩
  · intro x hx hit;obtain ⟨t,ht,hg,he⟩:=yes x hx hit;refine ⟨t,ht,?_⟩
    rintro (j|⟨w,i⟩)
    · have h:=hg j;cases dd:d j <;> simp [strictRows,mergeF,positive,home,orient,dd,H] at h ⊢ <;> linarith
    have h:=abs_lt.mp (he i);cases w <;> simp [mergeF,positive,home,orient] <;> linarith [h.1,h.2]
  intro x hx hit t ht weak
  apply no x hx hit t ht;constructor
  · intro j;have h:=weak (.inl j);cases dd:d j <;> simp [weakRows,mergeF,positive,home,orient,dd,H] at h ⊢ <;> linarith
  intro i
  have lo:=weak (.inr (true,i));have hi:=weak (.inr (false,i))
  simp only [mergeF,positive,home,orient,Sum.elim_inr,zero_mul,add_zero,ite_true,ite_false,Bool.false_eq_true] at lo hi
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block

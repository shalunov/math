module
public import PfaffManyBank14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
variable {I J:Type} {n m:ℕ}
def input (m:ℕ) (i:Fin n) : Fin ((n+m)+1) := (i.castAdd m).succ
def slot (n:ℕ) (i:Fin m) : Fin ((n+m)+1) := (i.natAdd n).succ
def pre (w:Space ((n+m)+1)) : Space n := fun i=>w (input m i)
def raised (m:ℕ) (p:ParamPoly I n) : ParamPoly I (((n+m)+1)+m) := rename (fun i=>(input m i).castAdd m) p
def tests (A:Fin m→Atom I n) (P:J→ParamPoly I n) (D:ParamPoly I n) : Option (J⊕(Fin m×Bool))→ParamPoly I (((n+m)+1)+m)
  | none=>raised m D*X ((0:Fin ((n+m)+1)).castAdd m)-1
  | some (.inl i)=>raised m (P i)
  | some (.inr (i,false))=>raised m (A i).arg-X ((slot n i).castAdd m)
  | some (.inr (i,true))=>raised m (A i).out-X (i.natAdd ((n+m)+1))
theorem raised_at (A:Fin m→Atom I n) (p:ParamPoly I n) (q:I→ℝ) (w:Space ((n+m)+1)) :
    readPoly (raised m p) q (lift (fun i=>(A i).tag) (slot n) w)=readPoly p q (pre w) := by
  unfold raised readPoly specialise;rw [map_rename,eval_rename];congr 2
  funext i;simp [lift,Function.comp_def,pre]

theorem raw_cut (T:EqualityCover m) [Fintype I] [Fintype J] (A:Fin m→Atom I n) (P:J→ParamPoly I n) (D:ParamPoly I n) :
    ∃K,∀q,PieceCover K {z|(∀i,(A i).hit q z) ∧ (∀i,readPoly (P i) q z=0) ∧ readPoly D q z≠0} := by
  let e:=fun i=>(A i).tag
  let B:=tests A P D
  obtain ⟨K,cap⟩:=T _ _ _ e (slot n) B
  refine ⟨K,fun q=>?_⟩
  let g:=lift e (slot n)
  let W:=Z e (slot n) B q
  have eq (w:Space ((n+m)+1)) : w∈W ↔ readPoly D q (pre w)*w 0=1 ∧ (∀i,readPoly (P i) q (pre w)=0) ∧
      ∀i,readPoly (A i).arg q (pre w)=w (slot n i) ∧ readPoly (A i).out q (pre w)=value (e i) (w (slot n i)) := by
    have f (i:Fin ((n+m)+1)) : readPoly (X (i.castAdd m)) q (g w)=w i := by simp [readPoly,specialise,g,lift]
    have h (i:Fin m) : readPoly (X (i.natAdd ((n+m)+1))) q (g w)=value (e i) (w (slot n i)) := by simp [readPoly,specialise,g,lift]
    have zero : readPoly (B none) q (g w)=readPoly D q (pre w)*w 0-1 := by
      change eval _ (specialise _ (_*_-1))=_
      simp only [map_sub,map_mul,map_one];change readPoly (raised m D) q (g w)*readPoly (X _) q (g w)-1=_
      rw [f,show readPoly (raised m D) q (g w)=_ from raised_at A D q w]
    have book (i:Fin m) : (readPoly (B (some (.inr (i,false)))) q (g w)=0 ↔ readPoly (A i).arg q (pre w)=w (slot n i)) ∧
        (readPoly (B (some (.inr (i,true)))) q (g w)=0 ↔ readPoly (A i).out q (pre w)=value (e i) (w (slot n i))) := by
      constructor
      · change eval _ (specialise _ (_-_))=0 ↔ _;simp only [map_sub]
        change readPoly (raised m (A i).arg) q (g w)-readPoly (X _) q (g w)=0 ↔ _
        rw [f,show readPoly (raised m (A i).arg) q (g w)=_ from raised_at ..,sub_eq_zero]
      change eval _ (specialise _ (_-_))=0 ↔ _;simp only [map_sub]
      change readPoly (raised m (A i).out) q (g w)-readPoly (X _) q (g w)=0 ↔ _
      rw [h,show readPoly (raised m (A i).out) q (g w)=_ from raised_at ..,sub_eq_zero]
    change (∀i,readPoly (B i) q (g w)=0) ↔ _
    constructor
    · intro hh
      exact ⟨sub_eq_zero.mp (zero ▸ hh none),
        fun i=>(raised_at A (P i) q w) ▸ hh (some (.inl i)),
        fun i=>⟨(book i).1.mp (hh _),(book i).2.mp (hh _)⟩⟩
    rintro ⟨z,p,hs⟩ (_|(i|⟨i,s⟩))
    · rw [zero,z,sub_self]
    · exact (raised_at A (P i) q w).trans (p i)
    cases s
    · exact (book i).1.mpr (hs i).1
    exact (book i).2.mpr (hs i).2
  have cv:PieceCover K (pre '' W):=pieces_image (cap q) (continuous_pi fun i=>continuous_apply (input m i)).continuousOn
  convert! cv using 1;ext z;constructor
  · rintro ⟨ha,hp,nz⟩
    let w:Space ((n+m)+1):=Fin.cons (readPoly D q z)⁻¹ (Fin.append z (fun i=>readPoly (A i).arg q z))
    have left:pre w=z := by unfold pre;funext i;simp [w,input]
    have right i : w (slot n i)=readPoly (A i).arg q z := by simp [w,slot]
    refine ⟨w,(eq w).mpr ?_,left⟩
    rw [left];exact ⟨mul_inv_cancel₀ nz,hp,fun i=>⟨(right i).symm,(ha i).trans (congrArg _ (right i).symm)⟩⟩
  rintro ⟨w,hw,rfl⟩
  obtain ⟨unit,p,rows⟩:=(eq w).mp hw
  refine ⟨fun i=>(rows i).2.trans (congrArg _ (rows i).1.symm),p,?_⟩
  intro zero;simpa [zero] using unit
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end

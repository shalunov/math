module
public import PfaffRawRegular14
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Pair14
variable {I J : Type} {d:ℕ}
abbrev TPar (I J:Type) := I⊕(J×Bool)
def pack (q:I→ℝ) (v:J→ℝ×ℝ) : TPar I J→ℝ := Sum.elim q (fun p=>if p.2 then (v p.1).2 else (v p.1).1)
def embedP (p:ParamPoly I d) : ParamPoly (TPar I J) d := MvPolynomial.map (rename Sum.inl).toRingHom p
theorem embed_at (p:ParamPoly I d) (q:I→ℝ) (v:J→ℝ×ℝ) : specialise (pack q v) (embedP p) = specialise q p := by
  unfold specialise embedP;rw [MvPolynomial.map_map]
  congr 1;ext s <;> simp [pack]
def slopeP (p:ParamPoly I 2) (j:J) : ParamPoly (TPar I J) 2 :=
  embedP p - C (X (.inr (j,true)))*X 1
def shiftP (p:ParamPoly I 2) (j:J) : ParamPoly (TPar I J) 2 := slopeP p j - C (X (.inr (j,false)))
def tilted (p:ParamPoly I 2) (q:I→ℝ) (s:ℝ) := specialise q p-C s*X 1
theorem slope_at (p:ParamPoly I 2) (j:J) (q:I→ℝ) (v:J→ℝ×ℝ) :
    specialise (pack q v) (slopeP p j)=tilted p q (v j).2 := by
  simp only [slopeP,map_sub,map_mul,embed_at,tilted]
  simp [specialise,pack]
theorem shift_at (p:ParamPoly I 2) (j:J) (q:I→ℝ) (v:J→ℝ×ℝ) :
    specialise (pack q v) (shiftP p j)=tilted p q (v j).2-C (v j).1 := by
  simp only [shiftP,map_sub,slope_at];simp [specialise,pack]
def emptyRows : Fin 0→ParamPoly (TPar I J) 2 := Fin.elim0
def sys (e:J→Bool) (a b:J→ParamPoly I 2) (j k:J) :=
  system (e j) (e k) (embedP (a j)) (shiftP (b j) j) (embedP (a k)) (shiftP (b k) k) emptyRows
def val (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (j:J) (z:Space 2) :=
  readPoly (b j) q z-value (e j) (readPoly (a j) q z)
def meet (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (v:J→ℝ×ℝ) (j:J) (z:Space 2) :=
  val e a b q j z=(v j).1+(v j).2*z 1
def nz (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (v:J→ℝ×ℝ) (j k:J) (z:Space 2) :=
  readPoly (contact (sys e a b j k)) (pack q v) z≠0
theorem meet_iff (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (v:J→ℝ×ℝ) (j:J) (z:Space 2) :
    meet e a b q v j z ↔ readPoly (shiftP (b j) j) (pack q v) z=value (e j) (readPoly (embedP (a j)) (pack q v) z) := by
  simp only [meet,val,readPoly,shift_at,embed_at,tilted,map_sub,map_mul,eval_C,eval_X];constructor <;> intro h <;> linarith

theorem bound [Fintype I] [Fintype J] (e:J→Bool) (a b:J→ParamPoly I 2) (j k:J) :
    ∃K,∀q v,Size (fun z=>meet e a b q v j z ∧ meet e a b q v k z ∧ nz e a b q v j k z) K := by
  obtain ⟨K,H⟩ := two_leaf_transverse (e j) (e k) (embedP (a j)) (shiftP (b j) j) (embedP (a k)) (shiftP (b k) k) emptyRows
  refine ⟨K,fun q v s hs=>H (pack q v) s (fun z hz=>?_)⟩
  obtain ⟨hj,hk,det⟩ := hs z hz
  exact ⟨fun i=>i.elim0,(meet_iff ..).mp hj,(meet_iff ..).mp hk,det⟩

def sel (j k:J) : Fin 2→J := ![k,j]
def G (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (s:J→ℝ) (j k:J) :=
  rawMap (fun i=>e (sel j k i)) (fun i=>specialise q (a (sel j k i))) (fun i=>tilted (b (sel j k i)) q (s (sel j k i)))
theorem G_smooth (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (s:J→ℝ) (j k:J) :
    ContDiff ℝ 1 (G e a b q s j k) := contDiff_pi.mpr fun _=>residual_smooth _ _ _
theorem ok (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (v:J→ℝ×ℝ) (j k:J) (z:Space 2)
    (hj:meet e a b q v j z) (hk:meet e a b q v k z)
    (reg:(fderiv ℝ (G e a b q (fun l=>(v l).2) j k) z).det≠0) : nz e a b q v j k z := by
  let T := sel j k
  have hit : G e a b q (fun l=>(v l).2) j k z = fun i=>(v (T i)).1 := by
    funext i
    have row (i:Fin 2) (p:meet e a b q v (T i) z) :
        G e a b q (fun l=>(v l).2) j k z i=(v (T i)).1 := by
      change eval z (tilted (b (T i)) q (v (T i)).2)-value _ (eval z (specialise q (a (T i))))=_
      simp only [tilted,map_sub,map_mul,eval_X,eval_C]
      rcases p with p
      unfold meet val readPoly at p
      linarith
    fin_cases i
    · exact row 0 hk
    exact row 1 hj
  have out := raw_regular _ _ _ z _ hit reg
  unfold nz readPoly;rw [contact_at]
  convert! out using 3
  funext i;fin_cases i
  · change Constraint.leaf _ _ _=Constraint.leaf _ _ _
    rw [embed_at,shift_at];rfl
  change Constraint.leaf _ _ _=Constraint.leaf _ _ _
  rw [embed_at,shift_at];rfl
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Pair14
end

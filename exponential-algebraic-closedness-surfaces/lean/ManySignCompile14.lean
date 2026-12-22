module
public import ZeroCompile14
public import PfaffManyBank14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Compile
open Many14 Path.RealSigns EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns
variable {S I J : Type} {n d k m : ℕ}
def scalarSlack (s:Fin 3) (x u:ℝ) := if s=0 then u^2*(-x)-1 else if s=1 then x else u^2*x-1
theorem invSquare (a:ℝ) : (∃v:ℝ,v^2*a-1=0) ↔ 0<a := by
  constructor
  · rintro ⟨v,h⟩;by_contra! hn;nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg v) hn]
  intro ha;refine ⟨(Real.sqrt a)⁻¹,?_⟩;rw [inv_pow,Real.sq_sqrt ha.le,inv_mul_cancel₀ ha.ne'];ring
theorem slack_iff (s:Fin 3) (x:ℝ) : (∃u,scalarSlack s x u=0) ↔ sgn3 x=s := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · fin_cases s <;> simp [scalarSlack,invSquare,sgn3,hx,hx.ne,not_lt_of_ge hx.le]
    simpa using (invSquare (-x)).mpr (neg_pos.mpr hx)
  · fin_cases s <;> simp [scalarSlack,sgn3]
  · fin_cases s <;> simp [scalarSlack,invSquare,sgn3,hx,hx.ne',not_lt_of_ge hx.le]
    intro u hu;nlinarith [mul_nonneg (sq_nonneg u) hx.le]
def incl (d m k:ℕ) : Fin (d+m)→Fin ((d+k)+m) :=
  Fin.addCases (fun i:Fin d=>(i.castAdd k).castAdd m) (fun i:Fin m=>i.natAdd (d+k))
def prv (k:ℕ) (z:Space (d+k)) : Space d := fun i=>z (i.castAdd k)
def extra (d:ℕ) (z:Space (d+k)) : Space k := fun i=>z (i.natAdd d)
theorem lift_incl (e:Fin m→Bool) (j:Fin m→Fin d) (w:Space (d+k)) :
    lift e (fun i=>(j i).castAdd k) w ∘ incl d m k=lift e j (prv k w) := by
  funext i;cases i using Fin.addCases with
  | left i=>simp [incl,lift,prv]
  | right i=>simp [incl,lift,prv]
def slackRow (tag:Fin k→Fin 3) (p:Fin k→ParamPoly I (d+m)) (i:Fin k) : ParamPoly I ((d+k)+m) :=
  let old:=MvPolynomial.rename (incl d m k) (p i)
  let u:ParamPoly I ((d+k)+m):=X ((i.natAdd d).castAdd m)
  if tag i=0 then u^2*(-old)-1 else if tag i=1 then old else u^2*old-1
theorem read_row (tag:Fin k→Fin 3) (p:Fin k→ParamPoly I (d+m)) (q:I→ℝ) (e:Fin m→Bool) (j:Fin m→Fin d)
    (w:Space (d+k)) (i:Fin k) :
    readPoly (slackRow tag p i) q (lift e (fun v=>(j v).castAdd k) w)=
      scalarSlack (tag i) (readPoly (p i) q (lift e j (prv k w))) (extra d w i) := by
  have h:=lift_incl e j w
  unfold slackRow scalarSlack
  split_ifs <;> simp [readPoly,specialise,map_rename,eval_rename,h,extra,lift] at *
theorem sign_pieces [Fintype I] (hc:EqualityCover m) (e:Fin m→Bool) (j:Fin m→Fin d)
    (p:Fin k→ParamPoly I (d+m)) (tag:Fin k→Fin 3) :
    ∃K,∀q,PieceCover K {x:Space d|∀i,sgn3 (readPoly (p i) q (lift e j x))=tag i} := by
  classical
  obtain ⟨K,hK⟩:=hc I (Fin k) (d+k) e (fun i=>(j i).castAdd k) (slackRow tag p)
  refine ⟨K,fun q=>?_⟩
  have eq : prv (d:=d) k '' Z e (fun i=>(j i).castAdd k) (slackRow tag p) q =
      {x:Space d|∀i,sgn3 (readPoly (p i) q (lift e j x))=tag i} := by
    ext x;constructor
    · rintro ⟨w,hw,rfl⟩ i
      exact (slack_iff _ _).mp ⟨extra d w i,(read_row tag p q e j w i) ▸ hw i⟩
    intro hx
    choose u hu using fun i=>(slack_iff _ _).mpr (hx i)
    let w:=Fin.append x u
    have h₁:prv k w=x:=by funext i;exact Fin.append_left _ _ _
    have h₂:extra d w=u:=by funext i;exact Fin.append_right _ _ _
    refine ⟨w,fun i=>?_,h₁⟩
    rw [read_row,h₁,h₂];exact hu i
  rw [←eq]
  exact pieces_image (hK q) ((continuous_pi (fun i=>continuous_apply (i.castAdd k))).continuousOn)
theorem zeros_pieces_to_cuts [Fintype I] (hc:EqualityCover m) (e:Fin m→Bool) (j:Fin m→Fin d)
    {F:(I→ℝ)→Set (Space (d+m))} (hF:Format false F) :
    ∃K,∀q,PieceCover K {x:Space d|lift e j x∈F q} := by
  classical
  obtain ⟨k,P,Q,H⟩:=signs_of_format hF
  choose K HK using (fun t:{s:Fin k→Fin 3//Q s}=>sign_pieces hc e j P t.val)
  refine ⟨Fintype.card (Σt,Fin (K t)),fun q=>pieces_join (fun t=>HK t q) ?_⟩
  ext x;simp only [mem_setOf_eq,mem_iUnion]
  apply (H (q,lift e j x)).trans
  constructor
  · exact fun h=>⟨⟨_,h⟩,fun _=>rfl⟩
  rintro ⟨s,hs⟩
  exact (funext hs) ▸ s.property
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Compile

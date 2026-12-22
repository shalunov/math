module
public import TwoLive14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Compile
open Path.RealSigns EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns
variable {S I J : Type} {n d k m : ℕ}
def pRing (I : Type) (d:ℕ) : Params ((I→ℝ)×Space d) where
  test f:=∃p:ParamPoly I d,∀z,f z=readPoly p z.1 z.2
  const c:=⟨C (C c),by intros;simp [readPoly,specialise]⟩
  add:=by rintro f g ⟨p,hp⟩ ⟨r,hr⟩;exact ⟨p+r,fun z=>by simp [hp,hr,readPoly]⟩
  mul:=by rintro f g ⟨p,hp⟩ ⟨r,hr⟩;exact ⟨p*r,fun z=>by simp [hp,hr,readPoly]⟩
theorem pInputs : Path.RealSigns.Inputs (joint (parameters I) (vars d)) (pRing I d) id := by
  rintro _ (⟨_,⟨i,rfl⟩,rfl⟩|⟨_,⟨j,rfl⟩,rfl⟩)
  · refine ⟨⟨C (X i),fun z=>?_⟩,(pRing I d).const 0⟩;simp [readPoly,specialise]
  refine ⟨⟨X j,fun z=>?_⟩,(pRing I d).const 0⟩;simp [readPoly,specialise]
def SignBank {d:ℕ} {I:Type} (F:((I→ℝ)×Space d)→Prop) :=
  ∃m:ℕ,∃P:Fin m→ParamPoly I d,∃Q:(Fin m→Fin 3)→Prop,∀z,F z↔Q (fun i=>sgn3 (readPoly (P i) z.1 z.2))
theorem signs_of_semi {F:((I→ℝ)×Space d)→Prop} (h:Semi (pRing I d) F) : SignBank F := by
  classical
  induction h with
  | @pos f hf =>
    obtain ⟨p,hp⟩:=hf;refine ⟨1,fun _=>p,fun s=>s 0=2,fun z=>?_⟩
    change 0 < f z ↔ sgn3 (readPoly p z.1 z.2)=2
    rw [hp];exact Block.sign_pos true _
  | neg _ ih =>
    obtain ⟨m,P,Q,H⟩:=ih;exact ⟨m,P,fun s=>¬Q s,fun z=>not_congr (H z)⟩
  | conj _ _ ih jh =>
    obtain ⟨m,P,Q,H⟩:=ih;obtain ⟨l,R,B,E⟩:=jh
    refine ⟨m+l,Fin.append P R,fun s=>Q (fun i=>s (i.castAdd l)) ∧ B (fun i=>s (i.natAdd m)),fun z=>?_⟩
    simpa using and_congr (H z) (E z)
theorem signs_of_format {F:(I→ℝ)→Set (Space d)} (h:Format false F) :
    SignBank (fun z:((I→ℝ)×Space d)=>z.2∈F z.1) :=
  signs_of_semi (eliminate (projection tarski_query) h _ id pInputs)

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Compile

module
public import StrictFaceLimit16
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone
variable {n q m N:ℕ}
def incidenceComplete (v:HExp q N m) (c:Vec m):Prop := ∀H,HEval v c H=0 ↔∃z∈HSupport v c,‖z‖=1∧Through H z
theorem support_nonzero_smul (v:HExp q N m) (c:Vec m) (z:Vec N) (s:ℂ) (ns:s≠0):s •z∈HSupport v c ↔z∈HSupport v c:=by
  exact ⟨fun h H th=>h H ((through_scale ns).mpr th),fun h H th=>h H ((through_scale ns).mp th)⟩
theorem scaled_support (v:HExp q N m) (c:Vec m) (D:Vec N) (nd:∀i,D i≠0) (z:Vec N):
    diagV D z∈HSupport v (scaledRecord v c D) ↔ z∈HSupport v c:=by
  refine ⟨fun h H th=>?_,fun h H th=>?_⟩
  · let G:HBlocks q N:=fun l j=>H l j/D j
    have eq:scaledRows D G=H:=by funext l j;exact div_mul_cancel₀ _ (nd j)
    have he:=h G ((scaled_through _ _ _).mp (eq.symm ▸ th))
    rwa [scaled_heval,eq] at he
  · rw [scaled_heval];exact h _ ((scaled_through _ _ _).mpr th)
theorem scaled_complete (v:HExp q N m) (c:Vec m) (complete:incidenceComplete v c) (D:Vec N) (nd:∀i,D i≠0):
    incidenceComplete v (scaledRecord v c D):=by
  intro H
  refine ⟨fun hz=>?_,fun ⟨z,m,_,t⟩=>m H t⟩
  obtain ⟨z,m,size,th⟩:=(complete (scaledRows D H)).mp (by rwa [←scaled_heval])
  let y:=diagV D z
  have yn:y≠0:=diag_nz D nd (by intro e;simp [e] at size)
  let s:ℂ:=(‖y‖:ℂ)⁻¹
  have sn:s≠0:=inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr yn))
  refine ⟨s • y,(support_nonzero_smul _ _ y s sn).2 ((scaled_support v c D nd z).2 m),?_,(through_scale sn).2 ((scaled_through D H z).mp th)⟩
  simp [s,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr yn)]
theorem heval_smul_support (v:HExp q N m) (c:Vec m) (a:ℂ) (nz:a≠0):HSupport v (a • c)=HSupport v c:=by
  ext z;simp [HSupport,heval_multiple,mul_eq_zero,nz]
theorem heval_smul_complete (v:HExp q N m) {c:Vec m} (complete:incidenceComplete v c) (a:ℂ) (nz:a≠0):
    incidenceComplete v (a • c):=by
  intro H;rw [heval_smul_support _ _ _ nz,heval_multiple,mul_eq_zero,or_iff_right nz];exact complete H
theorem face_complete (v:HExp q (n+1) m) {c:Vec m} (inj:Function.Injective v) (nz:c≠0)
    (complete:incidenceComplete v c) (u:Space n):incidenceComplete v (inCoeff c (costDir v u)):=by
  obtain ⟨a,an,lim,nn⟩:=face_limit v c nz u
  let C (j:ℕ):=a j • scaledRecord v c (faceDir u j)
  have inc (j):incidenceComplete v (C j):=heval_smul_complete _ (scaled_complete v c complete _ (fun _=>Complex.exp_ne_zero _)) _ (an j)
  exact limit_incidence _ C _ (fun j=>HSupport v (C j)) lim (fun _=>Subset.rfl)
    (fun j H=>(inc j H).mp) (distinct_live inj nn)
def toricSupport (v:HExp q (n+1) m) (c:Vec m):Set (Point n):={p|p.1=0 ∧ Torus p.2 ∧ Fin.cons 1 p.2∈HSupport v c}
theorem face_dir_zero (u:Space n) (j:ℕ):faceDir u j 0=1:=by simp [faceDir,expV,realShift,negHead]
theorem face_dir_succ (u:Space n) (j:ℕ) (i:Fin n):faceDir u j i.succ=(Real.exp (-rayTime j *u i):ℂ):=by
  simp [faceDir,expV,realShift,negHead,Complex.ofReal_exp]
end EAC.ResultI.Phase15
end

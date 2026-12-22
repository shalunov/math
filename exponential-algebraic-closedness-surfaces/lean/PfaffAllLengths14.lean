module
public import PfaffManyGradCap14
public import PfaffManyClip14
public import PfaffRawCuts14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Uniform.SurfaceSigns
variable {m:ℕ}
theorem base_cover : EqualityCover 0 := by
  intro I J _ _ d e j P
  have id (x:Space d) : lift e j x=x := by
    funext i
    have eq:=congrFun (source_lift e j x) i
    change lift e j x (i.castAdd 0)=x i at eq
    rw [show i.castAdd 0=i from Fin.ext rfl] at eq;exact eq
  have fmt : Format false (Z e j P) := by
    apply format_of;intro α U q x hq hx
    change Form false U (fun w=>∀i,readPoly (P i) (q w) (lift e j (x w))=0)
    simp only [id];exact Form.all _ (fun i=>Uniform.eq (read_term (P i) hq hx) (Uniform.c 0))
  have h0 : SliceGraph (I:=I) (n:=d) false (fun _ _=>(0:ℝ)) := fun _ _ h=>Uniform.eq (Uniform.c 0) h
  obtain ⟨K,H⟩:=one_leaf_pieces false fmt (X:=fun _ _=>0) (Y:=fun _ _=>0) (fun hx hz hy=>Uniform.eq (Uniform.c 0) hy) (fun hx hz hy=>Uniform.eq (Uniform.c 0) hy)
  refine ⟨K,fun q=>?_⟩
  simpa [value] using H q
theorem root_next (T:EqualityCover m) : RootBound (m+1) := by
  intro I _ d A P
  let D:=contact (body A P)
  let V (q:I→ℝ) := {z|(∀i:Fin m,(A i.succ).hit q z) ∧ (∀i,readPoly (P i) q z=0) ∧ readPoly D q z≠0}
  obtain ⟨K,hK⟩:=raw_cut T (fun i=>A i.succ) P D
  refine ⟨K,fun q=>?_⟩
  let B (i:Fin (m+1)) := ((A i).row).instanceAt q
  let R (i:Fin d) : Constraint (d+(m+1)) := .polynomial (specialise q (P i))
  let rows:=stack m (fun i=>B i.succ) R
  have det:specialise q D=jacobian (Fin.cons (B 0) rows) := by
    change specialise q (contact (body A P))=_
    rw [contact_at,body,all_map (fun i=>(A i).row) (fun i=>TConstraint.polynomial (P i)) (fun c=>c.instanceAt q)];rfl
  have eq:regularCurve rows (B 0)=V q := by
    ext z
    have old : (∀i,(rows i).holds z) ↔ (∀i:Fin m,(A i.succ).hit q z) ∧ (∀i,readPoly (P i) q z=0) :=
      all_stack (fun i=>B i.succ) R (fun v=>v.holds z)
    change ((∀i,(rows i).holds z) ∧ eval z (jacobian (Fin.cons (B 0) rows))≠0) ↔ _
    rw [old,←det]
    exact and_assoc
  have bound:=transverse_count rows (B 0) (show PieceCover K (regularCurve rows (B 0)) from eq.symm ▸ hK q)
  intro s hs;apply bound s;intro z hz
  obtain ⟨allA,allP,nz⟩:=hs z hz
  exact ⟨eq.symm ▸ ⟨fun i=>allA i.succ,allP,nz⟩,allA 0⟩
/-- Arbitrarily many independently evaluated real exponential or arctangent
graphs, arbitrary numbers of unconstrained real auxiliary coordinates and
arbitrary polynomial equality tests in the full graph. The number of
connected pieces depends on the fixed family, never on the real parameters. -/
theorem all_lengths (m:ℕ) : EqualityCover m := by
  induction m with
  | zero=>exact base_cover
  | succ m ih=>
    apply unbound;intro I J _ _ d e j P
    exact compact_cap (root_next ih) e j P
theorem all_transverse (m:ℕ) : RootBound (m+1) := root_next (all_lengths m)
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end

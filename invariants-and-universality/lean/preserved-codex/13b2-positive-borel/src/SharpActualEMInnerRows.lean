import SharpActualEMInnerCompare
import SharpMarkedDefCompare
import SharpActualEMAssignmentPrefixes
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U A : V.obj}
/-- Comparison for all original internal roots and ordinary as well
as nonstandard lengths. The ambient assignment is replaced by using
the actual push closure of the restricted frame. -/
theorem sharp_actual_em_frame_rows
    (J : SharpTruthFrame V U A) (root : SharpFrameRootSyntax J)
    (codes : SharpEMParserRoots V J.C) (seed : ∃ a, V.mem a J.E)
    {W : V.obj} (literal : sharpLiteralMarkedDef V A U W) :
    ∀ X, V.mem X W ↔ ∃ c a, V.mem c J.C ∧ V.mem a J.E ∧ sharpFrameDefines J c a X := by
  obtain ⟨P,N,Entry,W',syn,real,full,input,rows⟩ := sharp_native_parser_frame V U A
  obtain ⟨_,_,one⟩ := sharp_literal_marked_def_exists_unique V A U
  have same : W = W' := (one W literal).trans (one W' real).symm
  subst W'
  have nr := sharp_root_syntax_of_literal syn
  have nrows := sharp_native_rows_iff_frame_rows N input rows
  intro X
  rw [nrows]
  constructor
  · rintro ⟨c,a,cc,ae,h⟩
    obtain ⟨e,k,i,em,km,io,rfl,rank,grammar⟩ := (syn.2.1 c).mp cc
    obtain ⟨B,b,ib,bo,sub,reads⟩ := sharp_rooted_literal_reads syn.1 em km grammar rank io
    obtain ⟨D,finger⟩ := sharp_actual_syntax_fingerprint ib bo sub reads
    obtain ⟨e',k',finger',jc⟩ := codes.realize P e k i B b D syn.1 em km rank grammar finger
    have nc (j : V.obj) (jb : V.mem j B) : V.mem (V.ordered (V.ordered e k) j) N.C :=
      (syn.2.1 _).mpr ⟨e,k,j,em,km,V.omega_ord.1 _ bo _ (sub _ jb),rfl,rank,grammar⟩
    have tag (t u v : V.obj) (ub : V.mem u B) :
        sharpTagAt V e t u v ↔ sharpTagAt V e' t u v :=
      (finger.2.2.2.1 _ _ _ ub).trans (finger'.2.2.2.1 _ _ _ ub).symm
    obtain ⟨R,matchR,rr⟩ := sharp_marked_root_frame_match N J nr root nc jc bo
      (fun t u v _ ub _ => tag t u v ub)
      (fun _ _ _ ub h => (reads _ _ _ ub h).2.1)
      (fun _ _ _ ub h => (reads _ _ _ ub ((tag _ _ _ ub).mpr h)).2.2)
    obtain ⟨q,qj,ag⟩ := sharp_actual_em_assignment_prefix full J.env J.closure seed bo ae
    exact ⟨_,q,jc _ ib,qj,(sharp_frame_rows_agree N J matchR cc (jc _ ib) ae qj
      (rr _ ib) ag X).mp h⟩
  · rintro ⟨c,a,cc,ae,h⟩
    obtain ⟨P',e,k,i,pp,em,km,io,rfl,rank,grammar,allC⟩ := codes.valid c cc
    have pe := V.laws.ext P' P fun p => (pp p).trans (syn.1 p).symm
    subst P'
    obtain ⟨B,b,ib,bo,sub,reads⟩ := sharp_rooted_literal_reads syn.1 em km grammar rank io
    have nc (j : V.obj) (jb : V.mem j B) : V.mem (V.ordered (V.ordered e k) j) N.C :=
      (syn.2.1 _).mpr ⟨e,k,j,em,km,V.omega_ord.1 _ bo _ (sub _ jb),rfl,rank,grammar⟩
    obtain ⟨R,matchR,rr⟩ := sharp_marked_root_frame_match N J nr root nc
      (fun j jb => allC j (V.omega_ord.1 _ bo _ (sub _ jb))) bo
      (fun _ _ _ _ _ _ => Iff.rfl)
      (fun _ _ _ ub h => (reads _ _ _ ub h).2.1) (fun _ _ _ ub h => (reads _ _ _ ub h).2.2)
    have an := (full a).mpr (J.env _ ae)
    exact ⟨_,a,nc _ ib,an,(sharp_frame_rows_agree N J matchR (nc _ ib) cc an ae
      (rr _ ib) (fun _ _ _ => Iff.rfl) X).mpr h⟩

end IU13B2.Dyadic.InternalTree.Loom

import SharpActualEMOrdinarySound
import SharpActualEMCompiler

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel

namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}

/-- Compile once, before choosing either interpretation of the ordinary
formula. The resulting index works on both tables of a realization. -/
theorem sharp_actual_em_ordinary_coverage (G : SharpEMDecoder V) (f : Formula) :
    ∃ c, SharpEMOrdinaryCode G f c := by
  obtain ⟨e,k,em,km,gr,rk,rd⟩ := emCompiler_sharp_compile_ordinary_formula G.literal.1 0 f
  let c := emCompiler_sharpProgramCode V e k
  have hc (i : Nat) : V.mem (c i) G.C := (G.literal.2.1 _).mpr
    ⟨e,k,_,em,km,emCompiler_sharp_tag_natural V i,rfl,rk,gr⟩
  obtain ⟨_,_,el,er,ml,mr,mk,fl,fr,bdy⟩ := G.literal
  have reads (i : Nat) (p : Formula) (ip : (i,p) ∈ emCompiler_sharpFormulaNodes 0 f)
      (t : Nat) (T : V.obj) (r : V.Rel G.C V.omega T (sharpRootRead V (sharpTag V t)))
      (j : V.obj) :
      V.atPair T (c i) j ↔ ∃ n, (t,i,n) ∈ emCompiler_sharpFormulaReads i p ∧ j = sharpTag V n :=
    emCompiler_sharp_program_atom_read V i t p (rd i p ip) (hc i) r j
  have kids (i : Nat) (p : Formula) (ip : (i,p) ∈ emCompiler_sharpFormulaNodes 0 f)
      (t : Nat) (T : V.obj) (r : V.Rel G.C G.C T (sharpChildRead V (sharpTag V t)))
      (j : V.obj) :
      V.atPair T (c i) j ↔ ∃ n, (t,i,n) ∈ emCompiler_sharpFormulaReads i p ∧ j = c n :=
    (emCompiler_sharp_program_child_read V i t p (rd i p ip) (hc i) r j).trans
      ⟨fun ⟨n,h,a,_⟩ => ⟨n,h,a⟩,fun ⟨n,h,a⟩ => ⟨n,h,a,a ▸ hc n⟩⟩
  have cert (p : Formula) (i : Nat) (ip : (i,p) ∈ emCompiler_sharpFormulaNodes 0 f) :
      SharpEMOrdinaryCode G p (c i) := by
    induction p generalizing i
    case' eq => apply SharpEMOrdinaryCode.eq
    case' mem => apply SharpEMOrdinaryCode.mem
    case' bot => apply SharpEMOrdinaryCode.bot
    case' imp a b ia ib =>
      obtain ⟨l,r⟩ := (emCompiler_sharp_formula_node_children 0 f i (.imp a b) ip).1 a b rfl
      refine SharpEMOrdinaryCode.imp ?_ (ia _ l) (ib _ r)
    case' all a ia =>
      have u := (emCompiler_sharp_formula_node_children 0 f i (.all a) ip).2 a rfl
      refine SharpEMOrdinaryCode.all ?_ (ia _ u)
    all_goals
      refine ⟨hc i,fun j => (reads i _ ip 0 _ el j).trans ?_,
        fun j => (reads i _ ip 1 _ er j).trans ?_,
        fun j => (reads i _ ip 2 _ ml j).trans ?_,
        fun j => (reads i _ ip 3 _ mr j).trans ?_,
        fun j h => (by have no := (reads i _ ip 4 _ mk j).mp h; simp [emCompiler_sharpFormulaReads] at no),
        fun j => (kids i _ ip 5 _ fl j).trans ?_,
        fun j => (kids i _ ip 6 _ fr j).trans ?_,
        fun j => (kids i _ ip 7 _ bdy j).trans ?_⟩
      all_goals simp [emCompiler_sharpFormulaReads]
  exact ⟨_,cert f 0 (emCompiler_sharp_formula_node_root 0 f)⟩

/-- The transfer of ordinary theory follows from the all-code table
transport of the actual realization. The valuation need not itself be
internally coded, since only finitely many external slots are read. -/
theorem sharp_actual_em_realized_theory
    {U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J : V.obj}
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (v : Nat → V.obj) (vh : ∀ n, V.mem (v n) H) (f : Formula) :
    sharpClassSat V.mem (fun x => V.mem x U) v f ↔
    sharpClassSat V.mem (fun x => V.mem x T) (fun n => V.app F (v n)) f := by
  exact sharp_actual_em_realized_ordinary q (sharp_actual_em_ordinary_coverage G) v vh f

end IU13B2.Dyadic.InternalTree.Loom

import SharpGroundFrameMount
import SharpActualMarkedBase
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- The genuine literal code/valuation compiler, exposing a complete
marked truth frame with exact formula and terminal row reads. -/
theorem sharp_native_parser_frame (V : ZFCModel.{0}) (U Par : V.obj) :
    ∃ (P : V.obj) (G : SharpTruthFrame V U Par) (Entry W : V.obj),
      sharpLiteralSyntax V P G.C G.EL G.ER G.ML G.MR G.Mk G.Fl G.Fr G.Bdy ∧
      sharpLiteralMarkedDef V Par U W ∧
      (∀ g, V.mem g G.E ↔ V.Map g V.omega U) ∧
      (∀ i x d, V.mem i G.D → V.mem x U → V.mem d G.D →
        (V.atPair Entry (V.ordered i x) d ↔ ∃ c g t, i = V.ordered c g ∧
          d = V.ordered c t ∧ sharpAssignmentPush V g t x)) ∧
      (∀ B, V.mem B W ↔ ∃ i, V.mem i G.D ∧ ∀ x, V.mem x B ↔
        V.mem x U ∧ ∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d G.S) := by
  obtain ⟨P,Codes,K,p,k,c,atoms,ops⟩ := sharp_grammar_decoder V V.omega
    (sharpChildrenTags V) (sharpLiteralMasks V)
  obtain ⟨EqL,el⟩ := atoms (sharpTag V 0)
  obtain ⟨EqR,er⟩ := atoms (sharpTag V 1)
  obtain ⟨MemL,ml⟩ := atoms (sharpTag V 2)
  obtain ⟨MemR,mr⟩ := atoms (sharpTag V 3)
  obtain ⟨Mark,a⟩ := atoms (sharpTag V 4)
  obtain ⟨fl,fr,bdy⟩ := sharp_child_tags V
  obtain ⟨Fl,fls,dfl⟩ := ops _ fl
  obtain ⟨Fr,frs,dfr⟩ := ops _ fr
  obtain ⟨Bdy,bs,db⟩ := ops _ bdy
  have less (i j : V.obj) (hi : V.mem i Codes) (hj : V.mem j Codes)
      (e : V.atPair Fl i j ∨ V.atPair Fr i j ∨ V.atPair Bdy i j) :
      V.mem (V.app K j) (V.app K i) := by
    rcases e with e|e|e
    · exact dfl i j hi hj e
    · exact dfr i j hi hj e
    · exact db i j hi hj e
  obtain ⟨E,D,Rank,A,L,R,Q,H,Entry,S,T,W,env,nodes,rk,children,atom,quant,left,right,body,input,
    eval,entrydef,terminal,w⟩ := sharp_parsed_def_step U Codes K EqL EqR MemL MemR Mark Par Fl Fr Bdy k less
  let G : SharpTruthFrame V U Par := {
    C := Codes, E := E, D := D, Rank := Rank,
    EL := EqL, ER := EqR, ML := MemL, MR := MemR, Mk := Mark, Fl := Fl, Fr := Fr, Bdy := Bdy,
    A := A, L := L, R := R, Q := Q, H := H, S := S,
    nodes := nodes, env := fun g => (env g).mp,
    closure := fun a x ha hx => by
      obtain ⟨b,mb,rd⟩ := sharp_assignment_push_exists hx ((env _).mp ha)
      exact ⟨b,(env _).mpr mb,rd⟩,
    ranking := rk, children := children,
    atomic := atom, quant := quant, left := left, right := right, body := body, truth := eval }
  have literal : sharpLiteralSyntax V P Codes EqL EqR MemL MemR Mark Fl Fr Bdy :=
    ⟨p,c,el,er,ml,mr,a,fls,frs,bs⟩
  exact ⟨P,G,Entry,W,literal,⟨P,Codes,EqL,EqR,MemL,MemR,Mark,Fl,Fr,Bdy,literal,
    E,D,Rank,A,L,R,Q,H,Entry,S,T,env,nodes,rk,children,atom,quant,left,right,body,input,
    eval,entrydef,terminal,w⟩,env,input,w⟩

end IU13B2.Dyadic.InternalTree.Loom

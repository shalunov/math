import SharpGroundMarkedHistory
import GroundRankStages16410
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom

def sharpPackedConstructible (V : ZFCModel.{0}) (p x : V.obj) : Prop :=
  ∃ a y, V.Ordinal a ∧ relativeLast V (sharpPackedMarkedStepBase V p) a y ∧ V.mem x y

def sharpLiteralConstructible (V : ZFCModel.{0}) (Par x : V.obj) : Prop :=
  ∃ a y, V.Ordinal a ∧ relativeLast V (sharpMarkedDefBase V Par) a y ∧ V.mem x y

theorem sharp_packed_constructible_definable (V : ZFCModel.{0}) (p x : Nat) :
    V.D (fun s => sharpPackedConstructible V (s p) (s x)) := by
  unfold sharpPackedConstructible
  apply D.some
  apply D.some
  exact (dRankOrdinal V 1).both
    ((relative_last_parameter_definable (sharp_packed_marked_step_base_definable V) (p+2) 1 0).both
      (D.atom V (x+2) 0))

theorem sharp_true_packed_marked_step (V : ZFCModel.{0}) (Par : V.obj) :
    ∃ p, ∀ U W, sharpPackedMarkedStepBase V p U W ↔ sharpMarkedDefBase V Par U W := by
  obtain ⟨P,Codes,K,p,k,c,atoms,ops⟩ := sharp_grammar_decoder V V.omega
    (sharpChildrenTags V) (sharpLiteralMasks V)
  obtain ⟨EqL,el⟩ := atoms (sharpTag V 0)
  obtain ⟨EqR,er⟩ := atoms (sharpTag V 1)
  obtain ⟨MemL,ml⟩ := atoms (sharpTag V 2)
  obtain ⟨MemR,mr⟩ := atoms (sharpTag V 3)
  obtain ⟨Mark,m⟩ := atoms (sharpTag V 4)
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
  refine ⟨sharpPackMarked V Codes EqL EqR MemL MemR Mark Fl Fr Bdy Par,?_⟩
  intro U W
  rw [sharp_packed_marked_step_base_exact]
  unfold sharpMarkedDecodedDefBase sharpMarkedDefBase
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · intro q
    exact ⟨P,Codes,EqL,EqR,MemL,MemR,Mark,Fl,Fr,Bdy,⟨p,c,el,er,ml,mr,m,fls,frs,bs⟩,q⟩
  · intro q
    obtain ⟨W₀,dec,_⟩ := sharp_decoded_def_exists_unique
      (U := U) (EqL := EqL) (EqR := EqR) (MemL := MemL) (MemR := MemR)
      (Mark := Mark) (Par := Par) k less
    obtain ⟨F,_,unique⟩ := sharp_literal_marked_def_exists_unique V Par U
    have eq : W = W₀ := (unique W q).trans (unique W₀
      ⟨P,Codes,EqL,EqR,MemL,MemR,Mark,Fl,Fr,Bdy,⟨p,c,el,er,ml,mr,m,fls,frs,bs⟩,dec⟩).symm
    exact eq.symm ▸ dec

/-- A literal membership-language formula defines the actual internally
iterated marked class for each mark, including arbitrary new marks. The
only extra parameter is the actual set-coded fixed grammar and that mark. -/
theorem sharp_constructible_class_formula (V : ZFCModel.{0}) (Par : V.obj) :
    ∃ p : V.obj, ∃ d : Formula, ∀ x, d.holds V.mem (push x (V.env p)) ↔ sharpLiteralConstructible V Par x := by
  obtain ⟨p,hp⟩ := sharp_true_packed_marked_step V Par
  obtain ⟨d,hd⟩ := sharp_packed_constructible_definable V 1 0
  have eq : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V Par := by
    funext u w
    exact propext (hp u w)
  exact ⟨p,d,fun x => (hd (push x (V.env p))).trans (by
    change sharpPackedConstructible V p x ↔ sharpLiteralConstructible V Par x
    unfold sharpPackedConstructible sharpLiteralConstructible
    rw [eq])⟩

end IU13B2.Dyadic.InternalTree.Loom

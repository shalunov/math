import SharpDecodedDefUnique
import SharpLiteralDef
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

def sharpLiteralSyntax (V : ZFCModel.{0})
    (P Codes EqL EqR MemL MemR Mark Fl Fr Bdy : V.obj) : Prop :=
  V.Product V.omega V.omega P ∧
  (∀ c, V.mem c Codes ↔ ∃ e k i, V.Map e V.omega (V.power P) ∧
    V.Map k V.omega V.omega ∧ V.mem i V.omega ∧ c = V.ordered (V.ordered e k) i ∧
    sharpParserRanks V (sharpChildrenTags V) e k ∧
    sharpCodeGrammar V V.omega (sharpLiteralMasks V) e) ∧
  V.Rel Codes V.omega EqL (sharpRootRead V (sharpTag V 0)) ∧
  V.Rel Codes V.omega EqR (sharpRootRead V (sharpTag V 1)) ∧
  V.Rel Codes V.omega MemL (sharpRootRead V (sharpTag V 2)) ∧
  V.Rel Codes V.omega MemR (sharpRootRead V (sharpTag V 3)) ∧
  V.Rel Codes V.omega Mark (sharpRootRead V (sharpTag V 4)) ∧
  V.Rel Codes Codes Fl (sharpChildRead V (sharpTag V 5)) ∧
  V.Rel Codes Codes Fr (sharpChildRead V (sharpTag V 6)) ∧
  V.Rel Codes Codes Bdy (sharpChildRead V (sharpTag V 7))

def sharpLiteralMarkedDef (V : ZFCModel.{0}) (Par U W : V.obj) : Prop :=
  ∃ P Codes EqL EqR MemL MemR Mark Fl Fr Bdy,
    sharpLiteralSyntax V P Codes EqL EqR MemL MemR Mark Fl Fr Bdy ∧
    sharpDecodedDef V U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W

private theorem literal_rel_unique {V : ZFCModel.{0}} {D E L R : V.obj}
    {read : V.obj → V.obj → Prop} (l : V.Rel D E L read) (r : V.Rel D E R read) :
    L = R := by
  apply V.laws.ext
  intro p
  constructor
  · intro hp
    obtain ⟨x,y,hx,hy,rfl⟩ := l.1 p hp
    exact (r.2 x y hx hy).mpr ((l.2 x y hx hy).mp hp)
  · intro hp
    obtain ⟨x,y,hx,hy,rfl⟩ := r.1 p hp
    exact (l.2 x y hx hy).mpr ((r.2 x y hx hy).mp hp)

/-- No language, assignment, rank, or valuation table is a free parameter.
The exact finite grammar and one mark Par determine a unique actual Def set. -/
theorem sharp_literal_marked_def_exists_unique (V : ZFCModel.{0}) (Par U : V.obj) :
    ∃ W, sharpLiteralMarkedDef V Par U W ∧
      ∀ W', sharpLiteralMarkedDef V Par U W' → W' = W := by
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
  obtain ⟨W,w,uniq⟩ := sharp_decoded_def_exists_unique
    (U := U) (EqL := EqL) (EqR := EqR) (MemL := MemL) (MemR := MemR)
    (Mark := Mark) (Par := Par) k less
  refine ⟨W,⟨P,Codes,EqL,EqR,MemL,MemR,Mark,Fl,Fr,Bdy,
    ⟨p,c,el,er,ml,mr,a,fls,frs,bs⟩,w⟩,?_⟩
  intro W' h
  unfold sharpLiteralMarkedDef at h
  obtain ⟨P',Codes',EqL',EqR',MemL',MemR',Mark',Fl',Fr',Bdy',syn,w'⟩ := h
  unfold sharpLiteralSyntax at syn
  obtain ⟨p',c',el',er',ml',mr',a',fls',frs',bs'⟩ := syn
  have pe : P' = P := V.laws.ext P' P fun x => (p' x).trans (p x).symm
  subst P'
  have ce : Codes' = Codes := V.laws.ext Codes' Codes fun x => (c' x).trans (c x).symm
  subst Codes'
  obtain rfl := literal_rel_unique el' el
  obtain rfl := literal_rel_unique er' er
  obtain rfl := literal_rel_unique ml' ml
  obtain rfl := literal_rel_unique mr' mr
  obtain rfl := literal_rel_unique a' a
  obtain rfl := literal_rel_unique fls' fls
  obtain rfl := literal_rel_unique frs' frs
  obtain rfl := literal_rel_unique bs' bs
  exact uniq W' w'

end IU13B2.Dyadic.InternalTree.Loom

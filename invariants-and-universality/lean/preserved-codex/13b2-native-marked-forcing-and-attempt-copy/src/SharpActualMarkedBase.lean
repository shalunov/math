import SharpActualMarkedHierarchy
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- At the empty domain there is exactly one definable subset. This
literal case is necessary because the full environment graph Omega→∅
does not exist. Nonempty domains still use the actual marked compiler. -/
def sharpMarkedDefAtBase (V : ZFCModel.{0})
    (Omega Empty U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W : V.obj) : Prop :=
  (U = Empty ∧ ∀ x, V.mem x W ↔ x = Empty) ∨
  (U ≠ Empty ∧ sharpDecodedDefAt V Omega Empty U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W)

def sharpMarkedDecodedDefBase (V : ZFCModel.{0})
    (U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W : V.obj) : Prop :=
  (U = V.empty ∧ W = V.singleton V.empty) ∨
  (U ≠ V.empty ∧ sharpDecodedDef V U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W)

def sharpMarkedDefBase (V : ZFCModel.{0}) (Par U W : V.obj) : Prop :=
  (U = V.empty ∧ W = V.singleton V.empty) ∨
  (U ≠ V.empty ∧ sharpLiteralMarkedDef V Par U W)

theorem sharp_marked_def_at_base_exact (V : ZFCModel.{0})
    (U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W : V.obj) :
    sharpMarkedDefAtBase V V.omega V.empty U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W ↔
      sharpMarkedDecodedDefBase V U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W := by
  unfold sharpMarkedDefAtBase sharpMarkedDecodedDefBase
  apply or_congr
  · apply and_congr Iff.rfl
    constructor
    · intro e
      exact V.laws.ext _ _ fun x => (e x).trans ((V.laws.pair_spec _ _ _).trans (Iff.of_eq (or_self _))).symm
    · rintro rfl
      exact fun x => (V.laws.pair_spec _ _ _).trans (Iff.of_eq (or_self _))
  · exact and_congr Iff.rfl (sharp_decoded_def_at_exact V _ _ _ _ _ _ _ _ _ _ _ _)

theorem sharp_marked_def_base_exists_unique (V : ZFCModel.{0}) (Par U : V.obj) :
    ∃ W, sharpMarkedDefBase V Par U W ∧ ∀ W', sharpMarkedDefBase V Par U W' → W' = W := by
  by_cases e : U = V.empty
  · exact ⟨_,.inl ⟨e,rfl⟩,fun W' h => h.elim And.right (fun k => (k.1 e).elim)⟩
  · obtain ⟨W,h,uniq⟩ := sharp_literal_marked_def_exists_unique V Par U
    exact ⟨W,.inr ⟨e,h⟩,fun W' q => q.elim (fun k => (e k.1).elim) (fun k => uniq _ k.2)⟩

def sharpPackedMarkedStepBase (V : ZFCModel.{0}) (p U W : V.obj) : Prop :=
  ∃ Omega Empty Codes EqL EqR MemL MemR Mark Fl Fr Bdy Par t1 t2 t3 t4 t5 t6 t7 t8 t9 t10,
    p = V.ordered Omega t1 ∧ t1 = V.ordered Empty t2 ∧
    t2 = V.ordered Codes t3 ∧ t3 = V.ordered EqL t4 ∧
    t4 = V.ordered EqR t5 ∧ t5 = V.ordered MemL t6 ∧
    t6 = V.ordered MemR t7 ∧ t7 = V.ordered Mark t8 ∧
    t8 = V.ordered Fl t9 ∧ t9 = V.ordered Fr t10 ∧ t10 = V.ordered Bdy Par ∧
    sharpMarkedDefAtBase V Omega Empty U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W

theorem sharp_packed_marked_step_base_definable (V : ZFCModel.{0}) (p i j : Nat) :
    V.D (fun s => sharpPackedMarkedStepBase V (s p) (s i) (s j)) := by
  unfold sharpPackedMarkedStepBase sharpMarkedDefAtBase
  repeat first
    | apply sharp_decoded_def_at_definable
    | apply D.orderedEq
    | apply D.equal
    | apply D.iff
    | apply D.every
    | apply D.atom
    | apply D.either
    | apply D.neg
    | apply D.some
    | apply D.both

theorem sharp_packed_marked_step_base_exact (V : ZFCModel.{0})
    (Codes EqL EqR MemL MemR Mark Fl Fr Bdy Par U W : V.obj) :
    sharpPackedMarkedStepBase V (sharpPackMarked V Codes EqL EqR MemL MemR Mark Fl Fr Bdy Par) U W ↔
      sharpMarkedDecodedDefBase V U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W := by
  constructor
  · rintro ⟨o,e,c,a,b,m,n,k,f,r,d,p,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,
      h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,run⟩
    unfold sharpPackMarked at h0
    obtain ⟨rfl,et⟩ := ordered_inj (M := V) h0
    obtain ⟨rfl,et⟩ := ordered_inj (M := V) (et.trans h1)
    obtain ⟨rfl,et⟩ := ordered_inj (M := V) (et.trans h2)
    obtain ⟨rfl,et⟩ := ordered_inj (M := V) (et.trans h3)
    obtain ⟨rfl,et⟩ := ordered_inj (M := V) (et.trans h4)
    obtain ⟨rfl,et⟩ := ordered_inj (M := V) (et.trans h5)
    obtain ⟨rfl,et⟩ := ordered_inj (M := V) (et.trans h6)
    obtain ⟨rfl,et⟩ := ordered_inj (M := V) (et.trans h7)
    obtain ⟨rfl,et⟩ := ordered_inj (M := V) (et.trans h8)
    obtain ⟨rfl,et⟩ := ordered_inj (M := V) (et.trans h9)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (et.trans h10)
    exact (sharp_marked_def_at_base_exact V _ _ _ _ _ _ _ _ _ _ _ _).mp run
  · intro run
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      (sharp_marked_def_at_base_exact V _ _ _ _ _ _ _ _ _ _ _ _).mpr run⟩

/-- Literal marked hierarchy in the original model, with internally
coded successor and union at the limit, and arbitrary internal ordinal length. -/
theorem sharp_actual_marked_history_base (V : ZFCModel.{0}) (Par a : V.obj) (ord : V.Ordinal a) :
    ∃ F, relativeHistory V (sharpMarkedDefBase V Par) a F := by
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
  let code := sharpPackMarked V Codes EqL EqR MemL MemR Mark Fl Fr Bdy Par
  have less (i j : V.obj) (hi : V.mem i Codes) (hj : V.mem j Codes)
      (e : V.atPair Fl i j ∨ V.atPair Fr i j ∨ V.atPair Bdy i j) :
      V.mem (V.app K j) (V.app K i) := by
    rcases e with e|e|e
    · exact dfl i j hi hj e
    · exact dfr i j hi hj e
    · exact db i j hi hj e
  have step_eq (U W : V.obj) :
      sharpPackedMarkedStepBase V code U W ↔ sharpMarkedDefBase V Par U W := by
    rw [sharp_packed_marked_step_base_exact]
    unfold sharpMarkedDecodedDefBase sharpMarkedDefBase
    apply or_congr Iff.rfl
    apply and_congr Iff.rfl
    constructor
    · intro q
      exact ⟨P,Codes,EqL,EqR,MemL,MemR,Mark,Fl,Fr,Bdy,⟨p,c,el,er,ml,mr,m,fls,frs,bs⟩,q⟩
    · intro q
      obtain ⟨W₀,dec,unused⟩ := sharp_decoded_def_exists_unique
        (U := U) (EqL := EqL) (EqR := EqR) (MemL := MemL) (MemR := MemR)
        (Mark := Mark) (Par := Par) k less
      obtain ⟨F,hF,unique⟩ := sharp_literal_marked_def_exists_unique V Par U
      have eq : W = W₀ := (unique W q).trans (unique W₀
        ⟨P,Codes,EqL,EqR,MemL,MemR,Mark,Fl,Fr,Bdy,⟨p,c,el,er,ml,mr,m,fls,frs,bs⟩,dec⟩).symm
      exact eq.symm ▸ dec
  have total (z : V.obj) : ∃ x, sharpPackedMarkedStepBase V code z x := by
    obtain ⟨x,h,_⟩ := sharp_marked_def_base_exists_unique V Par z
    exact ⟨x,(step_eq _ _).mpr h⟩
  have unique (z x y : V.obj) (hx : sharpPackedMarkedStepBase V code z x)
      (hy : sharpPackedMarkedStepBase V code z y) : x = y := by
    obtain ⟨v,hv,un⟩ := sharp_marked_def_base_exists_unique V Par z
    exact (un _ ((step_eq _ _).mp hx)).trans (un _ ((step_eq _ _).mp hy)).symm
  obtain ⟨F,r⟩ := relative_history_with_parameter code
    (sharp_packed_marked_step_base_definable V) unique total ord
  have same : sharpPackedMarkedStepBase V code = sharpMarkedDefBase V Par :=
    funext fun U => funext fun W => propext (step_eq U W)
  exact ⟨F,same ▸ r⟩

end IU13B2.Dyadic.InternalTree.Loom

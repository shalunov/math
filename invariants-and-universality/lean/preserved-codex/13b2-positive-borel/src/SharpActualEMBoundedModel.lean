import SharpActualEMMountedWords
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {U A O γ B Move : V.obj}

/-- One local term interpretation. The same names, assignment map, domain,
term graph, collapse, and actual truth sets are retained in every conjunct. -/
def sharpEMBoundedModel (G : SharpEMDecoder V) (U A O γ B Move T Theory : V.obj) : Prop :=
  ∃ Fixed Key Words Z α Stock E D I S R W H P Plus F E' D' I' S' R' W' Y J
      Terms L Eval C M N O',
    SharpEMMount V B Move γ A Fixed Key Words Z α Stock ∧
    SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J ∧
    V.Product G.C Words Terms ∧ V.sub L Terms ∧ V.Map Eval L H ∧
    V.Map C Fixed L ∧ (∀ i, V.mem i Fixed → V.app Eval (V.app C i) = i) ∧
    V.Map M B L ∧ (∀ i, V.mem i B → V.app Eval (V.app M i) = V.app Move i) ∧
    (∀ c w, V.mem c G.C → V.mem w Words →
      let g := V.app α w
      (V.mem (V.ordered c w) L ↔ V.mem (V.ordered c g) P) ∧
      (∀ x, V.atPair Eval (V.ordered c w) x ↔ V.atPair Plus (V.ordered c g) x) ∧
      (V.atPair S c g ↔ V.atPair S' c (V.app J g))) ∧
    V.Rel G.C Words Theory (fun c w => V.atPair S c (V.app α w)) ∧
    V.Rel G.C Words Theory (fun c w => V.atPair S' c (V.app J (V.app α w))) ∧
    V.Map N B T ∧
    (∀ i, V.mem i B → V.app N i = V.app F (V.app Move i) ∧
      V.Ordinal (V.app N i) ∧ V.mem γ (V.app N i)) ∧
    (∀ i j, V.mem i B → V.mem j B → V.mem i j → V.mem (V.app N i) (V.app N j)) ∧
    (∀ w n i, V.mem w Words → V.mem n V.omega → V.mem i B →
      V.atPair w n (V.ordered V.empty i) → V.app (V.app J (V.app α w)) n = V.app N i) ∧
    (∀ w n x, V.mem w Words → V.mem n V.omega → V.mem x Fixed →
      V.atPair w n (V.ordered (V.succ V.empty) x) → V.app (V.app J (V.app α w)) n = x) ∧
    sharpEMMinima V T O' ∧ (∀ x y, V.mem x H → V.mem y H →
      (V.atPair O' (V.app F x) (V.app F y) ↔ V.atPair O x y)) ∧
    ∀ c g, V.mem c G.C → V.mem g Y →
      let i := V.ordered c g
      let j := V.ordered c (V.app J g)
      (V.mem i P ↔ ∃ t, V.mem t T ∧ V.atPair R' j t) ∧
      (V.mem i P →
        let x := V.app Plus i
        V.mem x H ∧ V.atPair R' j (V.app F x) ∧
          ∀ t, V.mem t T → V.atPair R' j t → V.app F x = t ∨ V.atPair O' (V.app F x) t)

/-- Realize one actually mounted block in the old marked carrier U.
No indiscernibility or all-ordinals premise on the bounded collapse is used. -/
theorem sharp_actual_em_bounded_model (G : SharpEMDecoder V)
    (tr : V.isTrans U) (wo : sharpEMMinima V U O)
    (og : V.Ordinal γ) (ag : V.sub A γ) (gu : V.mem γ U) (au : V.mem A U)
    (mm : V.Map Move B U) (ord : ∀ i, V.mem i B → V.Ordinal (V.app Move i))
    (high : ∀ i, V.mem i B → V.mem γ (V.app Move i))
    (inc : ∀ i j, V.mem i B → V.mem j B → V.mem i j → V.mem (V.app Move i) (V.app Move j)) :
    ∃ T Theory, V.isTrans T ∧ V.mem γ T ∧ V.mem A T ∧
      sharpEMBoundedModel G U A O γ B Move T Theory := by
  obtain ⟨Fixed,Key,Words,Z,α,Stock,zu,gz,bz,az,mz,mount⟩ :=
    sharp_actual_em_mount_at_seed tr gu au mm
  obtain ⟨E,D,I,S,R,W,H,P,Plus,T,F,E',D',I',S',R',W',Y,J,q⟩ :=
    sharp_actual_em_realized_collapse G tr wo og ag zu gz bz az
  obtain ⟨Terms,L,Eval,C,M,terms,sub,em,cm,cr,mm',mr,read⟩ :=
    sharp_actual_em_mounted_evaluation mount q
  obtain ⟨N,nm,nr,ni⟩ := sharp_actual_em_descend_labels q mz bz ord high inc
  obtain ⟨Theory,old,new,mov,fix⟩ := sharp_actual_em_stored_diagram mount q
  obtain ⟨O',wo',orr,val⟩ := sharp_actual_em_descend_selector q wo
  exact ⟨T,Theory,q.trans,q.inside.1,q.inside.2,Fixed,Key,Words,Z,α,Stock,
    E,D,I,S,R,W,H,P,Plus,F,E',D',I',S',R',W',Y,J,Terms,L,Eval,C,M,N,O',
    mount,q,terms,sub,em,cm,cr,mm',mr,read,old,new,nm,nr,ni,
    fun w n i ww nw ib e => (mov w n i ww nw ib e).trans (nr i ib).1.symm,
    fix,wo',orr,val⟩

end IU13B2.Dyadic.InternalTree.Loom

import SharpLiteralDef
import SharpTruthBisim
import SharpPrefixAssignment
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {Codes E D U n B : V.obj}

def sharpSameCodePrefix (V : ZFCModel.{0}) (n p q : V.obj) : Prop :=
  ∃ c a b, p = V.ordered c a ∧ q = V.ordered c b ∧ sharpAssignmentAgree V n a b

theorem sharp_prefix_relation (V : ZFCModel.{0}) (D n : V.obj) :
    ∃ B, V.Rel D D B (sharpSameCodePrefix V n) := by
  obtain ⟨B,h⟩ := V.relate D D (V.env n)
    (fun s => sharpSameCodePrefix V (s 2) (s 0) (s 1))
    (by
      unfold sharpSameCodePrefix
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      exact (ZFCModel.D.orderedEq V 3 2 1).both ((ZFCModel.D.orderedEq V 4 2 0).both
        (sharp_assignment_agree_def V 8 1 0)))
  exact ⟨B,h⟩

theorem sharp_prefix_refl {p q : V.obj} (h : sharpSameCodePrefix V n p q) :
    sharpSameCodePrefix V n q p := by
  obtain ⟨c,a,b,hp,hq,agree⟩ := h
  exact ⟨c,b,a,hq,hp,fun i y hi => (agree i y hi).symm⟩

theorem sharp_prefix_edge_symm (rb : V.Rel D D B (sharpSameCodePrefix V n))
    (p q : V.obj) (h : V.atPair B p q) : V.atPair B q p := by
  obtain ⟨dp,dq⟩ := sharp_rel_bound rb p q h
  exact (rb.2 q p dq dp).mpr (sharp_prefix_refl ((rb.2 p q dp dq).mp h))

theorem sharp_prefix_binary_match {F L : V.obj}
    (nodes : V.Product Codes E D) (rb : V.Rel D D B (sharpSameCodePrefix V n))
    (rl : V.Rel D D L (fun p q => ∃ c c' e,
      p = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair F c c')) :
    sharpEdgeMatch V B L := by
  have forward (p q x : V.obj) (b : V.atPair B p q) (e : V.atPair L p x) :
      ∃ y, V.atPair L q y ∧ V.atPair B x y := by
    obtain ⟨dp,dq⟩ := sharp_rel_bound rb p q b
    obtain ⟨_,dx⟩ := sharp_rel_bound rl p x e
    obtain ⟨c,a,t,pdef,qdef,same⟩ := (rb.2 p q dp dq).mp b
    obtain ⟨c₁,c',s,ep,ex,l⟩ := (rl.2 p x dp dx).mp e
    have decode {z c e : V.obj} (hz : V.mem z D) (h : z = V.ordered c e) :
        V.mem c Codes ∧ V.mem e E := by
      obtain ⟨i,v,hi,hv,p⟩ := (nodes _).mp hz
      obtain ⟨e1,e2⟩ := ordered_inj (M := V) (h.symm.trans p)
      exact ⟨e1.symm ▸ hi,e2.symm ▸ hv⟩
    obtain ⟨ce,ae⟩ := ordered_inj (M := V) (pdef.symm.trans ep)
    have lex : V.atPair F c c' := ce.symm ▸ l
    have ed : x = V.ordered c' a := ae.symm ▸ ex
    have cd := (decode dx ed).1
    have te := (decode dq qdef).2
    have dy : V.mem (V.ordered c' t) D := (nodes _).mpr ⟨c',t,cd,te,rfl⟩
    exact ⟨_,(rl.2 _ _ dq dy).mpr ⟨c,c',t,qdef,rfl,lex⟩,
      (rb.2 _ _ dx dy).mpr ⟨c',a,t,ed,rfl,same⟩⟩
  intro p q b
  refine ⟨fun i e => forward p q i b e,?_⟩
  intro y e
  obtain ⟨x,h,b'⟩ := forward q p y (sharp_prefix_edge_symm rb p q b) e
  exact ⟨x,h,sharp_prefix_edge_symm rb y x b'⟩

theorem sharp_prefix_quantifier_match {F H : V.obj}
    (allAssignments : ∀ e, V.mem e E ↔ V.Map e V.omega U)
    (nodes : V.Product Codes E D) (rb : V.Rel D D B (sharpSameCodePrefix V n))
    (hn : V.mem n V.omega)
    (clip : ∀ p q, V.mem p D → V.atPair H p q → V.mem q D)
    (readH : ∀ p q, V.mem p D → V.mem q D →
      (V.atPair H p q ↔ ∃ c c' e t x, p = V.ordered c e ∧ q = V.ordered c' t ∧
        V.atPair F c c' ∧ V.mem x U ∧ sharpAssignmentPush V e t x)) :
    sharpEdgeMatch V B H := by
  have forward (p q x : V.obj) (b : V.atPair B p q) (e : V.atPair H p x) :
      ∃ y, V.atPair H q y ∧ V.atPair B x y := by
    obtain ⟨dp,dq⟩ := sharp_rel_bound rb p q b
    have dx := clip p x dp e
    obtain ⟨c,a,t,pdef,qdef,same⟩ := (rb.2 p q dp dq).mp b
    obtain ⟨c₁,c',s,u,z,ep,ex,l,uz,push⟩ := (readH p x dp dx).mp e
    have decode {w c e : V.obj} (hw : V.mem w D) (h : w = V.ordered c e) :
        V.mem c Codes ∧ V.mem e E := by
      obtain ⟨i,v,hi,hv,k⟩ := (nodes _).mp hw
      obtain ⟨e1,e2⟩ := ordered_inj (M := V) (h.symm.trans k)
      exact ⟨e1.symm ▸ hi,e2.symm ▸ hv⟩
    obtain ⟨ce,ae⟩ := ordered_inj (M := V) (pdef.symm.trans ep)
    have lex : V.atPair F c c' := ce.symm ▸ l
    have upd : sharpAssignmentPush V a u z := ae.symm ▸ push
    obtain ⟨cx,eu⟩ := decode dx ex
    have ht := (allAssignments _).mp (decode dq qdef).2
    obtain ⟨v,hv,pv⟩ := sharp_assignment_push_exists uz ht
    have dy : V.mem (V.ordered c' v) D :=
      (nodes _).mpr ⟨c',v,cx,(allAssignments _).mpr hv,rfl⟩
    have when := sharp_prefix_push ((allAssignments _).mp (decode dp pdef).2)
      ((allAssignments _).mp eu) hv hn upd pv same
    exact ⟨_,(readH _ _ dq dy).mpr ⟨c,c',t,v,z,qdef,rfl,lex,uz,pv⟩,
      (rb.2 _ _ dx dy).mpr ⟨c',u,v,ex,rfl,when⟩⟩
  intro p q b
  refine ⟨fun i e => forward p q i b e,?_⟩
  intro y e
  obtain ⟨x,h,b'⟩ := forward q p y (sharp_prefix_edge_symm rb p q b) e
  exact ⟨x,h,sharp_prefix_edge_symm rb y x b'⟩

end IU13B2.Dyadic.InternalTree.Loom

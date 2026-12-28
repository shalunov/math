import SharpMarkedCommonStage
import SharpConstructibleFormula
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpAppearsAt (V : ZFCModel.{0}) (p x a : V.obj) : Prop :=
  ∃ A, relativeLast V (sharpPackedMarkedStepBase V p) a A ∧ V.mem x A

def sharpLeastAppearance (V : ZFCModel.{0}) (p x a : V.obj) : Prop :=
  V.Ordinal a ∧ sharpAppearsAt V p x a ∧ ∀ b, V.mem b a → ¬ sharpAppearsAt V p x b

theorem sharp_appears_at_def (V : ZFCModel.{0}) (p x a : Nat) :
    V.D (fun s => sharpAppearsAt V (s p) (s x) (s a)) := by
  unfold sharpAppearsAt
  apply D.some
  exact (relative_last_parameter_definable (sharp_packed_marked_step_base_definable V)
    (p+1) (a+1) 0).both (D.atom V (x+1) 0)

theorem sharp_least_appearance_def (V : ZFCModel.{0}) (p x a : Nat) :
    V.D (fun s => sharpLeastAppearance V (s p) (s x) (s a)) := by
  unfold sharpLeastAppearance
  apply D.both (dRankOrdinal V a)
  apply D.both (sharp_appears_at_def V p x a)
  apply D.every
  exact (D.atom V 0 (a+1)).imp (sharp_appears_at_def V (p+1) (x+1) 0).neg

theorem sharp_least_appearance_unique {p x a b : V.obj}
    (ha : sharpLeastAppearance V p x a) (hb : sharpLeastAppearance V p x b) : a = b := by
  rcases sharp_ordinal_trichotomy ha.1 hb.1 with e|e|e
  · exact e
  · exact (hb.2.2 _ e ha.2.1).elim
  · exact (ha.2.2 _ e hb.2.1).elim

theorem sharp_least_appearance {p x a : V.obj} (oa : V.Ordinal a) (h : sharpAppearsAt V p x a) :
    ∃ b, sharpLeastAppearance V p x b := by
  obtain ⟨F,ff⟩ := V.cut (V.succ a) (push p (V.env x)) (fun s => sharpAppearsAt V (s 1) (s 2) (s 0))
    (sharp_appears_at_def V 1 2 0)
  change ∀ i, V.mem i F ↔ V.mem i (V.succ a) ∧ sharpAppearsAt V p x i at ff
  obtain ⟨b,bF,min⟩ := V.laws.foundation F (nonempty_set ((ff _).mpr
    ⟨(V.mem_succ _ _).mpr (.inr rfl),h⟩))
  obtain ⟨ba,haveb⟩ := (ff b).mp bF
  refine ⟨b,ord_mem (sharp_succ_ordinal oa) ba,haveb,?_⟩
  exact fun i hi yes => min i hi ((ff _).mpr ⟨(sharp_succ_ordinal oa).1 _ ba _ hi,yes⟩)

theorem sharp_marked_bounded_collection {Par T : V.obj}
    (hT : ∀ x, V.mem x T → sharpLiteralConstructible V Par x) :
    ∃ a A, V.Ordinal a ∧ relativeLast V (sharpMarkedDefBase V Par) a A ∧ V.sub T A := by
  obtain ⟨p,compat⟩ := sharp_true_packed_marked_step V Par
  have same : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V Par :=
    funext fun x => funext fun y => propext (compat x y)
  have atLeast (x : V.obj) (hx : V.mem x T) : ∃ a, sharpLeastAppearance V p x a := by
    obtain ⟨a,A,oa,ra,xA⟩ := hT _ hx
    exact sharp_least_appearance oa ⟨A,same.symm ▸ ra,xA⟩
  obtain ⟨φ,sem⟩ := sharp_least_appearance_def V 2 1 0
  have sem' (x a : V.obj) :
      φ.holds V.mem (push a (push x (V.env p))) ↔ sharpLeastAppearance V p x a :=
    sem (push a (push x (V.env p)))
  obtain ⟨R,rr⟩ := V.laws.replacement φ (V.env p) T (fun x hx => by
    obtain ⟨a,h⟩ := atLeast _ hx
    exact ⟨a,(sem' _ _).mpr h,fun b hb => sharp_least_appearance_unique ((sem' _ _).mp hb) h⟩)
  have read (a : V.obj) : V.mem a R ↔ ∃ x, V.mem x T ∧ sharpLeastAppearance V p x a :=
    (rr a).trans (exists_congr fun x => and_congr_right fun _ => sem' x a)
  let sup := V.sUnion R
  let a := V.succ sup
  have oSup : V.Ordinal sup := sharp_union_ordinals (fun i hi => by
    obtain ⟨_,_,h⟩ := (read i).mp hi
    exact h.1)
  have oa := sharp_succ_ordinal oSup
  obtain ⟨F,hF⟩ := sharp_actual_marked_history_base V Par a oa
  have mF := hF
  obtain ⟨_,_,rfl,m,_⟩ := mF
  have atTop := (m.2 a ((V.mem_succ _ _).mpr (.inr rfl))).2
  have hA : relativeLast V (sharpMarkedDefBase V Par) a (V.app F a) := ⟨F,hF,atTop⟩
  refine ⟨a,_,oa,hA,?_⟩
  intro x hx
  obtain ⟨i,oi,h,least⟩ := atLeast _ hx
  have iR := (read _).mpr ⟨x,hx,oi,h,least⟩
  have ia : V.mem i a := by
    rcases sharp_ordinal_trichotomy oi oSup with e|e|e
    · exact (V.mem_succ _ _).mpr (.inr e)
    · exact (V.mem_succ _ _).mpr (.inl e)
    · exact (not_self ((V.laws.union_spec R sup).mpr ⟨i,iR,e⟩)).elim
  obtain ⟨B,hB,xB⟩ := h
  exact sharp_marked_last_monotone oi oa (same ▸ hB) hA (.inr ia) _ xB
end IU13B2.Dyadic.InternalTree.Loom

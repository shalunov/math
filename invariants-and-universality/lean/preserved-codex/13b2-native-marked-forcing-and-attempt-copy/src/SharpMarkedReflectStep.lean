import SharpMarkedFiniteWitness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpReflectCandidate (V : ZFCModel.{0}) (fs : List Formula) (om p seed a b : V.obj) : Prop :=
  V.Ordinal b ∧ V.mem a b ∧ V.mem seed b ∧
    ∃ A B, relativeLast V (sharpPackedMarkedStepBase V p) a A ∧
      relativeLast V (sharpPackedMarkedStepBase V p) b B ∧ sharpFiniteWitness V om p A B fs

def sharpReflectStep (V : ZFCModel.{0}) (fs : List Formula) (om p seed a b : V.obj) : Prop :=
  (V.Ordinal a ∧ sharpReflectCandidate V fs om p seed a b ∧
    ∀ c, V.mem c b → ¬ sharpReflectCandidate V fs om p seed a c) ∨
  (¬ V.Ordinal a ∧ b = seed)

theorem sharp_reflect_candidate_def (V : ZFCModel.{0}) (fs : List Formula) (om p seed a b : Nat) :
    V.D (fun s => sharpReflectCandidate V fs (s om) (s p) (s seed) (s a) (s b)) := by
  unfold sharpReflectCandidate
  apply D.both (dRankOrdinal V b)
  apply D.both (D.atom V a b)
  apply D.both (D.atom V seed b)
  apply D.some
  apply D.some
  exact (relative_last_parameter_definable (sharp_packed_marked_step_base_definable V)
    (p+2) (a+2) 1).both ((relative_last_parameter_definable
    (sharp_packed_marked_step_base_definable V) (p+2) (b+2) 0).both
      (sharp_finite_witness_def V (om+2) (p+2) 1 0 fs))

theorem sharp_reflect_step_def (V : ZFCModel.{0}) (fs : List Formula) (om p seed a b : Nat) :
    V.D (fun s => sharpReflectStep V fs (s om) (s p) (s seed) (s a) (s b)) := by
  unfold sharpReflectStep
  apply D.either
  · apply D.both (dRankOrdinal V a)
    apply D.both (sharp_reflect_candidate_def V fs om p seed a b)
    exact D.every ((D.atom V 0 (b+1)).imp
      (sharp_reflect_candidate_def V fs (om+1) (p+1) (seed+1) (a+1) 0).neg)
  · exact (dRankOrdinal V a).neg.both (D.equal V b seed)

theorem sharp_reflect_step_unique {fs : List Formula} {om p seed a b c : V.obj}
    (h : sharpReflectStep V fs om p seed a b) (k : sharpReflectStep V fs om p seed a c) :
    b = c := by
  rcases h with ⟨oa,cb,hb⟩|⟨n,e⟩
  · rcases k with ⟨_,cc,hc⟩|⟨n,_⟩
    · rcases sharp_ordinal_trichotomy cb.1 cc.1 with e|e|e
      · exact e
      · exact (hc _ e cb).elim
      · exact (hb _ e cc).elim
    · exact (n oa).elim
  · exact k.elim (fun h => (n h.1).elim) (fun h => e.trans h.2.symm)

theorem sharp_reflect_step_total (V : ZFCModel.{0}) (fs : List Formula)
    (Par p seed a : V.obj) (oseed : V.Ordinal seed)
    (same : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V Par) :
    ∃ b, sharpReflectStep V fs V.omega p seed a b := by
  by_cases oa : V.Ordinal a
  · obtain ⟨F,hF⟩ := sharp_actual_marked_history_base V Par a oa
    have mF := hF
    obtain ⟨_,_,rfl,m,_⟩ := mF
    let A := V.app F a
    have hA : relativeLast V (sharpPackedMarkedStepBase V p) a A :=
      same.symm ▸ (show relativeLast V (sharpMarkedDefBase V Par) a A from
        ⟨F,hF,(m.2 _ ((V.mem_succ _ _).mpr (.inr rfl))).2⟩)
    obtain ⟨c,C,oc,hC,wC⟩ := sharp_marked_finite_formula_witness_bound V Par p A same fs
    let L := sharpListSet V [a,seed,c]
    have read (x : V.obj) : V.mem x L ↔ x = a ∨ x = seed ∨ x = c := by
      simpa [L] using sharp_list_set_iff V [a,seed,c] x
    let d := V.sUnion L
    let b := V.succ d
    have od : V.Ordinal d := sharp_union_ordinals (fun x hx =>
      ((read x).mp hx).elim (fun e => e.symm ▸ oa) (fun hh =>
        hh.elim (fun e => e.symm ▸ oseed) (fun e => e.symm ▸ oc)))
    have ob := sharp_succ_ordinal od
    have below (i : V.obj) (oi : V.Ordinal i) (hi : V.mem i L) : V.mem i b := by
      rcases sharp_ordinal_trichotomy oi od with e|e|e
      · exact (V.mem_succ _ _).mpr (.inr e)
      · exact (V.mem_succ _ _).mpr (.inl e)
      · exact (not_self ((V.laws.union_spec L d).mpr ⟨i,hi,e⟩)).elim
    obtain ⟨G,hG⟩ := sharp_actual_marked_history_base V Par b ob
    have mG := hG
    obtain ⟨_,_,rfl,m,_⟩ := mG
    have hB : relativeLast V (sharpMarkedDefBase V Par) b (V.app G b) :=
      ⟨G,hG,(m.2 _ ((V.mem_succ _ _).mpr (.inr rfl))).2⟩
    have cb := below c oc ((read _).mpr (.inr (.inr rfl)))
    have holder : sharpReflectCandidate V fs V.omega p seed a b :=
      ⟨ob,below a oa ((read _).mpr (.inl rfl)),below seed oseed ((read _).mpr (.inr (.inl rfl))),
        _,_,hA,same.symm ▸ hB,sharp_finite_witness_monotone wC
          (sharp_marked_last_monotone oc ob (same ▸ hC) hB (.inr cb))⟩
    obtain ⟨H,hh⟩ := V.cut (V.succ b) (push V.omega (push p (push seed (V.env a))))
      (fun s => sharpReflectCandidate V fs (s 1) (s 2) (s 3) (s 4) (s 0))
      (sharp_reflect_candidate_def V fs 1 2 3 4 0)
    change ∀ i, V.mem i H ↔ V.mem i (V.succ b) ∧ sharpReflectCandidate V fs V.omega p seed a i at hh
    obtain ⟨j,jH,min⟩ := V.laws.foundation H (nonempty_set ((hh _).mpr
      ⟨(V.mem_succ _ _).mpr (.inr rfl),holder⟩))
    obtain ⟨jb,havej⟩ := (hh j).mp jH
    exact ⟨j,.inl ⟨oa,havej,fun i hi h => min i hi ((hh _).mpr
      ⟨(sharp_succ_ordinal ob).1 _ jb _ hi,h⟩)⟩⟩
  · exact ⟨seed,.inr ⟨oa,rfl⟩⟩

def sharpReflectPack (V : ZFCModel.{0}) (fs : List Formula) (q a b : V.obj) : Prop :=
  ∃ om p seed mid, q = V.ordered om mid ∧ mid = V.ordered p seed ∧
    sharpReflectStep V fs om p seed a b

theorem sharp_reflect_pack_def (V : ZFCModel.{0}) (fs : List Formula) (q a b : Nat) :
    V.D (fun s => sharpReflectPack V fs (s q) (s a) (s b)) := by
  unfold sharpReflectPack
  apply D.some
  apply D.some
  apply D.some
  apply D.some
  exact (D.orderedEq V (q+4) 3 0).both ((D.orderedEq V 0 2 1).both
    (sharp_reflect_step_def V fs 3 2 1 (a+4) (b+4)))

theorem sharp_reflect_pack_exact (V : ZFCModel.{0}) (fs : List Formula) (om p seed a b : V.obj) :
    sharpReflectPack V fs (V.ordered om (V.ordered p seed)) a b ↔
      sharpReflectStep V fs om p seed a b := by
  constructor
  · rintro ⟨om',p',seed',mid,eq,h,g⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
    exact g
  · exact fun h => ⟨_,_,_,_,rfl,rfl,h⟩

theorem sharp_reflect_omega_history (V : ZFCModel.{0}) (fs : List Formula)
    (Par p seed : V.obj) (oseed : V.Ordinal seed)
    (same : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V Par) :
    ∃ F, relativeHistory V (sharpReflectStep V fs V.omega p seed) V.omega F := by
  let q := V.ordered V.omega (V.ordered p seed)
  have agree : sharpReflectPack V fs q = sharpReflectStep V fs V.omega p seed :=
    funext fun a => funext fun b => propext (sharp_reflect_pack_exact V fs _ _ _ _ _)
  have total (a : V.obj) : ∃ b, sharpReflectPack V fs q a b := by
    rw [agree]
    exact sharp_reflect_step_total V fs Par p seed a oseed same
  have uniq (a b c : V.obj) (h : sharpReflectPack V fs q a b) (k : sharpReflectPack V fs q a c) :
      b = c := sharp_reflect_step_unique (agree ▸ h) (agree ▸ k)
  obtain ⟨F,h⟩ := relative_history_with_parameter q (sharp_reflect_pack_def V fs) uniq total V.omega_ord
  exact ⟨F,agree ▸ h⟩
end IU13B2.Dyadic.InternalTree.Loom

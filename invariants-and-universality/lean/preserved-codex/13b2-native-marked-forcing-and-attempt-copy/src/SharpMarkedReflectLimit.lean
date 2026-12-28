import SharpMarkedReflectOmega
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

theorem sharp_marked_stage_exists (V : ZFCModel.{0}) (Par a : V.obj) (oa : V.Ordinal a) :
    ∃ A, relativeLast V (sharpMarkedDefBase V Par) a A := by
  obtain ⟨F,hF⟩ := sharp_actual_marked_history_base V Par a oa
  have h := hF
  obtain ⟨_,_,rfl,m,_⟩ := h
  exact ⟨_,F,hF,(m.2 _ ((V.mem_succ _ _).mpr (.inr rfl))).2⟩

theorem sharp_marked_limit_witness_stage (V : ZFCModel.{0}) (Par p seed : V.obj)
    (oseed : V.Ordinal seed)
    (same : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V Par) (fs : List Formula) :
    ∃ γ U, V.Ordinal γ ∧ V.mem seed γ ∧ relativeLast V (sharpMarkedDefBase V Par) γ U ∧
      sharpFiniteWitness V V.omega p U U fs := by
  obtain ⟨F,hF⟩ := sharp_reflect_omega_history V fs Par p seed oseed same
  have increasing := sharp_reflect_finite_increasing hF
  obtain ⟨γ,oγ,eγ,seedγ,readγ,belowγ,limγ⟩ := sharp_reflect_omega_limit hF
  obtain ⟨U,hU⟩ := sharp_marked_stage_exists V Par γ oγ
  have h := hF
  obtain ⟨_,_,rfl,mF,rF⟩ := h
  let Atd (i a A : V.obj) := V.mem i V.omega ∧ V.atPair F i a ∧ V.Ordinal a ∧
    relativeLast V (sharpMarkedDefBase V Par) a A
  have make (i : V.obj) (io : V.mem i V.omega) : ∃ a A, Atd i a A := by
    have e := (mF.2 _ ((V.mem_succ _ _).mpr (.inl io))).2
    have o := (increasing _ io _ e).1
    obtain ⟨A,hA⟩ := sharp_marked_stage_exists V Par _ o
    exact ⟨_,A,io,e,o,hA⟩
  have ordered (i a A j b B : V.obj) (iA : Atd i a A) (jB : Atd j b B) (ij : V.mem i j) :
      V.sub A B := by
    obtain ⟨io,ia,oa,hA⟩ := iA
    obtain ⟨jo,jb,ob,hB⟩ := jB
    exact sharp_marked_last_monotone oa ob hA hB (.inr ((increasing _ jo _ jb).2 _ _ ij ia))
  have capture (x : V.obj) (xU : V.mem x U) : ∃ i a A, Atd i a A ∧ V.mem x A := by
    obtain ⟨T,hT,eu⟩ := hU
    have h := hT
    obtain ⟨_,_,rfl,mt,rt⟩ := h
    have lim := (rt _ _ eu).2 limγ
    obtain ⟨j,J,jγ,jJ,xJ⟩ := (lim _).mp xU
    obtain ⟨i,a,io,ia,ja⟩ := (readγ j).mp jγ
    have oa := (increasing _ io _ ia).1
    have oj := ord_mem oγ jγ
    obtain ⟨A,hA⟩ := sharp_marked_stage_exists V Par a oa
    obtain ⟨B,hB⟩ := sharp_marked_stage_exists V Par j oj
    obtain ⟨K,hK,jB⟩ := hB
    have eq := sharp_marked_histories_overlap oγ oj hT hK _ _ _ jJ jB
    have BA := sharp_marked_last_monotone oj oa ⟨K,hK,jB⟩ hA (.inr ja)
    exact ⟨i,a,A,⟨io,ia,oa,hA⟩,BA _ (eq ▸ xJ)⟩
  have finite (w : Nat → V.obj) (hw : ∀ k, V.mem (w k) U) (n : Nat) :
      ∃ i a A, Atd i a A ∧ ∀ k, k < n → V.mem (w k) A := by
    induction n with
    | zero =>
      obtain ⟨a,A,h⟩ := make V.empty V.laws.infinity.1.1
      exact ⟨_,_,_,h,fun k hk => (Nat.not_lt_zero _ hk).elim⟩
    | succ n ih =>
      obtain ⟨i,a,A,cur,old⟩ := ih
      obtain ⟨j,b,B,new,atn⟩ := capture _ (hw n)
      rcases V.omega_ord.2.2 _ _ cur.1 new.1 with eq|ij|ji
      · subst j
        have ab := (map_at mF cur.2.1).symm.trans (map_at mF new.2.1)
        have s := sharp_marked_last_monotone cur.2.2.1 new.2.2.1 cur.2.2.2 new.2.2.2 (.inl ab)
        exact ⟨i,b,B,new,fun k hk => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with kl|rfl
          · exact s _ (old _ kl)
          · exact atn⟩
      · have s := ordered i a A j b B cur new ij
        exact ⟨j,b,B,new,fun k hk => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with kl|rfl
          · exact s _ (old _ kl)
          · exact atn⟩
      · have s := ordered j b B i a A new cur ji
        exact ⟨i,a,A,cur,fun k hk => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with kl|rfl
          · exact old _ kl
          · exact s _ atn⟩
  refine ⟨γ,U,oγ,seedγ,hU,?_⟩
  rintro f ff g gm ⟨x,xc,xf⟩
  let val := sharpExternalEnv V g
  have vU (k : Nat) : V.mem (val k) U := (gm.2 _ (sharp_tag_natural V k)).1
  obtain ⟨i,a,A,hA,kf⟩ := finite val vU (sharpFreeBound f + 1)
  obtain ⟨io,ia,oa,rA⟩ := hA
  obtain ⟨h,hm,he⟩ := sharp_pad_finite_external_assignment gm
    (kf 0 (by omega)) (sharpFreeBound f) (fun k hk => kf _ (by omega))
  have support (z : V.obj) : sharpClassSat V.mem (sharpPackedConstructible V p)
      (push z (sharpExternalEnv V g)) f ↔
      sharpClassSat V.mem (sharpPackedConstructible V p) (push z (sharpExternalEnv V h)) f := by
    apply sharp_finite_free_vars
    intro k hk
    cases k with
    | zero => rfl
    | succ k => exact (he _ (by omega)).symm
  have reform (z : V.obj) : sharpLitWitness V p g z f ↔ sharpLitWitness V p h z f :=
    (sharp_coded_witness_formula_agrees V gm f).trans ((support z).trans
      (sharp_coded_witness_formula_agrees V hm f).symm)
  have so := V.laws.infinity.1.2 _ io
  have is := (V.mem_succ i i).mpr (.inr rfl)
  let b := V.app F (V.succ i)
  have eb : V.atPair F (V.succ i) b := (mF.2 _ ((V.mem_succ _ _).mpr (.inl so))).2
  have step := (rF _ _ eb).1 _ _ is rfl ia
  obtain ⟨cand,least⟩ : sharpReflectCandidate V fs V.omega p seed a b ∧
      (∀ c, V.mem c b → ¬ sharpReflectCandidate V fs V.omega p seed a c) :=
    step.elim (fun h => h.2) (fun h => (h.1 oa).elim)
  obtain ⟨ob,_,_,A',B,rA',rB,clos⟩ := cand
  have sA := sharp_marked_last_monotone oa oa rA (same ▸ rA') (.inl rfl)
  have hm' : V.Map h V.omega A' := ⟨hm.1,fun n hn =>
    ⟨sA _ (hm.2 _ hn).1,(hm.2 _ hn).2⟩⟩
  obtain ⟨z,zB,zf⟩ := clos f ff h hm' ⟨x,xc,(reform _).mp xf⟩
  exact ⟨z,sharp_marked_last_monotone ob oγ (same ▸ rB) hU (.inr (belowγ _ _ so eb)) _ zB,
    (reform _).mpr zf⟩
end IU13B2.Dyadic.InternalTree.Loom

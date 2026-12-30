import SharpActualEMSupportSet
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {v : Nat → V.obj} {A K U O C E S P b x y j β γ : V.obj} {J : V.obj → Prop}
  {m : Nat} {z : Fin m → V.obj}

/-- Transfer every internal instance of a change fixing a finite set to a single
ordinary formula over the class. The two truncated assignments have a
common tail, so no condition on irrelevant coordinates is lost. -/
theorem sharp_actual_em_inner_support (G : SharpEMGrammarAt V A v K)
    (vc : ∀ n, sharpLiteralConstructible V A (v n)) (kc : sharpLiteralConstructible V A K)
    (f : sharpEMCutFrame V A j U O C E S) (ab : V.sub A b)
    (bx : V.mem b x) (xy : V.mem x y) (yj : V.mem y j)
    (pc : sharpLiteralConstructible V A P) (supp : ∀ a, V.mem a P ↔ ∃ l, a = z l) :
    sharpClassSat V.mem (sharpLiteralConstructible V A)
      (push P (push b (push x (push y (push j v))))) sharpEMInnerSupportFormula ↔
      sharpEMSupportedChange V A b x y z U C S := by
  have Z := sharp_actual_em_inner_zf V A
  have oj := f.1.1
  have oy := ord_mem oj yj
  have ox := ord_mem oy xy
  have ob := ord_mem ox bx
  have bj := oj.1 _ yj _ (oy.1 _ xy _ bx)
  have lu := sharp_actual_em_order_last f.1.2
  have uc := sharp_marked_stage_is_member oj lu
  have au := (sharp_actual_em_history_mark ab oj bj lu).2.1
  obtain ⟨L,h,ec,sc⟩ := sharp_actual_em_old_frame G vc kc uc (nonempty_set au)
  have lc : L.C = v 0 := congrFun (h.params V.empty) 2
  have bit := @sharp_actual_em_inner_bit V A U v vc uc L h ec sc
  rw [sharp_actual_em_inner_support_syntax Z v vc G.omega G.marked pc (Z.ordinals _ ob)
    (Z.ordinals _ ox) (Z.ordinals _ oy) (Z.ordinals _ oj)]
  simp only [supp]
  constructor
  · rintro ⟨W,wc,ws,ok⟩
    have lw := (sharp_actual_em_inner_level G vc kc oj wc).mp ws
    have eq : W = U := by
      obtain ⟨_,r,rt⟩ := lw
      obtain ⟨_,s,st⟩ := lu
      exact sharp_marked_histories_overlap oj oj r s _ _ _ rt st
    subst W
    intro a d am dm moves c cc
    obtain ⟨R⟩ := sharp_actual_em_decoder V
    have dc : V.mem c R.C := sharp_actual_em_internal_frame_codes R f.2 ▸ cc
    obtain ⟨e,n,ev,nw,cmp⟩ := sharp_actual_em_inner_compare_prefix G R dc
    have compare := (cmp U L h.root lc _ _ _ f.2).2
    obtain ⟨r,rc,rm,rt,ra,ar⟩ := sharp_actual_em_inner_truncate uc au nw am
    obtain ⟨s,sc',sm,st,sd,ds⟩ := sharp_actual_em_inner_truncate uc au nw dm
    have mid : sharpEMInnerBit V A v U e r ↔ sharpEMInnerBit V A v U e s := by
      apply ok e r s ev rc sc' rm sm
      intro k kw
      by_cases kn : V.mem k n
      · rw [ar _ kn,ds _ kn]
        exact moves k kw
      · exact .inl ⟨(rt _ kw kn).trans (st _ kw kn).symm,.inl (rt _ kw kn)⟩
    exact (compare _ _ am ((h.full _).mpr ⟨rc,rm⟩) ra).trans
      ((bit ev rc).symm.trans (mid.trans ((bit ev sc').trans
        (compare _ _ dm ((h.full _).mpr ⟨sc',sm⟩) sd).symm)))
  · intro agree
    refine ⟨U,uc,(sharp_actual_em_inner_level G vc kc oj uc).mpr lu,?_⟩
    intro c a d cc ac dc am dm moves
    obtain ⟨cf,same⟩ := sharp_actual_em_inner_same G cc L h.root lc f.2
    exact (bit cc ac).trans ((same _ ((h.full a).mpr ⟨ac,am⟩)).symm.trans
      ((agree a d am dm moves c cf).trans
        ((same _ ((h.full d).mpr ⟨dc,dm⟩)).trans (bit cc dc).symm)))

/-- One formula for each external support length. The existential set
collects precisely the displayed names. Both assignments and the code
range over their full internal domains in the resulting comparison. -/
theorem sharp_actual_em_tail_support_formula (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) β) (m : Nat) :
    ∃ φ : Formula, ∀ b x y (z : Fin m → V.obj) j U O C E S,
      sharpEMCutFrame V A j U O C E S → V.sub A b →
      V.mem b x → V.mem x y → V.mem y j → sharpEMSupport V J y j z →
        (sharpClassSat V.mem (sharpLiteralConstructible V A) (sharpEMSupportEnv V A b x y z j) φ ↔
          sharpEMSupportedChange V A b x y z U C S) := by
  obtain ⟨v,p,k,prod,stock,G,vc,kc⟩ := sharp_actual_em_inner_parameters og ag tail
  obtain ⟨φ,read⟩ := sharp_actual_em_class_slots_substitution prod stock G vc 5 5
    sharpEMInnerSupportFormula
  refine ⟨sharpFEx (sharpFAnd (sharpEMSupportSet m) φ),?_⟩
  intro b x y z j U O C E S f ab bx xy yj hz
  let I := sharpLiteralConstructible V A
  have Z := sharp_actual_em_inner_zf V A
  have oj := f.1.1
  have oy := ord_mem oj yj
  have ox := ord_mem oy xy
  have ac : I A := G.marked ▸ vc 8
  have zc (l : Fin m) : I (z l) := Z.ordinals _ (ord_mem oj (hz.1 l).2.2)
  let s := sharpEMSupportEnv V A b x y z j
  have sc : ∀ n, I (s n) := by
    refine sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push
      (sharp_inner_env_push (sharp_inner_env_push ?_ ac) (Z.ordinals _ oj))
        (Z.ordinals _ oy)) (Z.ordinals _ ox)) (Z.ordinals _ (ord_mem ox bx))
    intro n
    split
    · exact zc _
    · exact ac
  have slots (l : Fin m) : s (l.val+5) = z l := by
    change (if h : l.val < m then z ⟨l.val,h⟩ else A) = z l
    rw [dite_eq_left l.isLt]
  have point {P : V.obj} (pc : I P) (supp : ∀ a, V.mem a P ↔ ∃ l, a = z l) :
      sharpClassSat V.mem I (push P s) φ ↔ sharpEMSupportedChange V A b x y z U C S := by
    refine (read (push P s) (sharp_inner_env_push sc pc) rfl).trans ?_
    have env : (fun n => if n < 5 then push P s n else v (n-5)) =
        push P (push b (push x (push y (push j v)))) := by
      funext n
      rcases n with _|_|_|_|_|n
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · simp only [show ¬ n + 1 + 1 + 1 + 1 + 1 < 5 by omega,ite_false,
          show n + 1 + 1 + 1 + 1 + 1 - 5 = n by omega]
        rfl
    rw [env]
    exact sharp_actual_em_inner_support G vc kc f ab bx xy yj pc supp
  simp only [sharp_sat_exist_class,sharp_sat_and_class]
  constructor
  · rintro ⟨P,pc,test,bit⟩
    exact (point pc ((sharp_actual_em_support_set_sat Z sc z slots pc).mp test)).mp bit
  · intro agree
    obtain ⟨P,pc,supp⟩ := sharp_actual_em_support_set_exists Z z zc
    exact ⟨P,pc,(sharp_actual_em_support_set_sat Z sc z slots pc).mpr supp,
      (point pc supp).mpr agree⟩

end IU13B2.Dyadic.InternalTree.Loom

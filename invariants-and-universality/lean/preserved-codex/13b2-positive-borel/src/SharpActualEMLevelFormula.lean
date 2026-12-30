import SharpActualEMLevelFrame
import SharpActualEMLevelHistory
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 48000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A U i K r γ t P : V.obj} {w : Nat → V.obj} {H : V.obj → Prop}

private theorem emMarkedSucc (x : V.obj) (xc : sharpLiteralConstructible V A x) :
    sharpLiteralConstructible V A (V.succ x) := by
  have eq : V.succ x = V.sUnion (V.pair x (V.singleton x)) := by
    apply V.laws.ext
    intro z
    rw [V.mem_succ,V.laws.union_spec]
    constructor
    · rintro (zx|e)
      · exact ⟨x,(V.laws.pair_spec _ _ _).mpr (.inl rfl),zx⟩
      · subst z
        exact ⟨V.singleton x,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
          (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
    · rintro ⟨y,yy,zy⟩
      rcases (V.laws.pair_spec _ _ _).mp yy with rfl|rfl
      · exact .inl zy
      · exact .inr (((V.laws.pair_spec _ _ _).mp zy).elim id id)
  exact eq.symm ▸ sharp_marked_insert xc xc

/-- One finite ordinary formula covers the seven operations used in
the history argument. Its parameter slots include A at position 8. -/
def sharpEMCondensationProbe : Formula :=
  sharpFAnd sharpEMSeedSentence (sharpFAnd sharpEMPushSentence
    (sharpFAnd sharpEMRowSepSentence (sharpFAnd sharpEMSuccessorSentence
      (sharpFAnd sharpEMUnionSentence (sharpFAnd sharpEMHistorySentence
        sharpEMConstructibleSentence)))))

theorem sharp_actual_em_old_probe {v : Nat → V.obj} {K : V.obj}
    (G : SharpEMGrammarAt V A v K) (vc : ∀ n, sharpLiteralConstructible V A (v n))
    (kc : sharpLiteralConstructible V A K) :
    sharpClassSat V.mem (sharpLiteralConstructible V A) v sharpEMCondensationProbe := by
  have Z := sharp_actual_em_inner_zf V A
  obtain ⟨seed,pushes⟩ := sharp_actual_em_old_assignment_sentences v vc G.omega G.zero
  have sep := sharp_actual_em_old_row_sep v vc
  unfold sharpEMCondensationProbe
  simp only [sharp_sat_and_class]
  refine ⟨seed,pushes,sep,(sharp_actual_em_successor_sentence Z.transitive v vc).mpr emMarkedSucc,
    (sharp_actual_em_union_sentence Z.transitive v vc).mpr (fun _ => sharp_marked_union),?_,?_⟩
  · intro i ic ord
    have oi := (sharp_inner_ordinal_absolute Z ic v).mp ord
    obtain ⟨F,hF⟩ := sharp_actual_marked_history_base V A i oi
    have fc := sharp_actual_em_inner_graph G vc kc oi hF
    exact (sharp_sat_exist_class _ _ _ _).mpr
      ⟨F,fc,(sharp_actual_em_inner_history G vc kc oi fc).mpr hF⟩
  · intro x xc
    exact (sharp_actual_em_relative_class G vc kc xc).mpr xc

/-- The probe supplies an actual graph at every ordinal in U. Every
such graph denotes the same marked stage, even if the ambient model
has nonstandard natural numbers. -/
theorem sharp_actual_em_probe_level (G : SharpEMGrammarAt V A w r)
    (tr : V.isTrans U) (wu : ∀ n, V.mem (w n) U)
    (probe : sharpClassSat V.mem (fun z => V.mem z U) w sharpEMCondensationProbe)
    (oi : V.Ordinal i) (iu : V.mem i U)
    (level : relativeLast V (sharpMarkedDefBase V A) i K) :
    V.mem K U ∧ ∀ Y, V.mem Y U →
      (sharpClassSat V.mem (fun z => V.mem z U) (push Y (push i w)) sharpEMLevelSyntax ↔
        Y = K) := by
  let I := fun z => V.mem z U
  have trans (x y : V.obj) (xu : I x) (yx : V.mem y x) : I y := tr _ xu _ yx
  unfold sharpEMCondensationProbe at probe
  simp only [sharp_sat_and_class] at probe
  obtain ⟨seed,pushes,sep,s,u,h,_⟩ := probe
  have step := sharp_actual_em_step_sound trans w wu G.zero sep
    (fun _ => sharp_actual_em_transitive_frame G tr wu seed pushes)
  have su := (sharp_actual_em_successor_sentence trans w wu).mp s
  have un := (sharp_actual_em_union_sentence trans w wu).mp u
  have read (F : V.obj) (fu : I F)
      (sat : sharpClassSat V.mem I (push F (push i w)) sharpFNewHistory) :
      relativeHistory V (sharpMarkedDefBase V A) i F :=
    sharp_actual_em_history_map trans fu step
      ((sharp_actual_em_history_decode trans su un w wu iu fu).mp sat)
  obtain ⟨H,hH,hK⟩ := level
  obtain ⟨F,fu,sat⟩ := (sharp_sat_exist_class _ _ _ _).mp
    (h i iu ((sharp_bounded_ord_truth tr iu w).mpr oi))
  have hF := read _ fu sat
  have fk : V.atPair F i K := by
    have same := sharp_marked_histories_overlap oi oi hF hH
    obtain ⟨_,_,rfl,m,_⟩ := hF
    have e := (m.2 _ ((V.mem_succ i i).mpr (.inr rfl))).2
    exact same _ _ _ e hK ▸ e
  refine ⟨sharp_actual_em_graph_value trans fu fk,?_⟩
  intro Y yu
  have test (R : V.obj) (ru : I R) :
      sharpClassSat V.mem I (push R (push Y (push i w)))
        (sharpFAnd (sharpRename (push 0 (fun n => n+2)) sharpFNewHistory)
          (sharpBAtPair 0 2 1).compile) ↔
        sharpClassSat V.mem I (push R (push i w)) sharpFNewHistory ∧ V.atPair R i Y := by
    let t := push R (push Y (push i w))
    have slots : t ∘ push 0 (fun n => n+2) = push R (push i w) := by
      funext n
      cases n <;> rfl
    have tc := sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push (I := I) wu iu) yu) ru
    rw [sharp_sat_and_class]
    exact and_congr ((sharp_class_rename V.mem I _ _ t).trans (by rw [slots]))
      (((sharpBAtPair 0 2 1).absolute I trans t tc).trans (sharp_bat_pair_sat _ _ _ _))
  unfold sharpEMLevelSyntax
  rw [sharp_sat_exist_class]
  constructor
  · rintro ⟨R,ru,sr⟩
    obtain ⟨hR,ry⟩ := (test R ru).mp sr
    exact sharp_marked_histories_overlap oi oi (read R ru hR) hH _ _ _ ry hK
  · intro eq
    exact ⟨F,fu,(test F fu).mpr ⟨sat,eq.symm ▸ fk⟩⟩

/-- In the original environment the first two coordinates are x and i.
Only the newly bound level occupies slot zero in the history test. -/
def sharpEMLevelMember : Formula :=
  sharpFEx (sharpFAnd (sharpRename (push 0 (fun n => n+2)) sharpEMLevelSyntax) (.mem 1 0))

theorem sharp_actual_em_level_formula (V : ZFCModel.{0}) :
    ∃ φ : Formula, ∀ A (w : Nat → V.obj) r U i K x,
      SharpEMGrammarAt V A w r → V.isTrans U → (∀ n, V.mem (w n) U) →
      sharpClassSat V.mem (fun z => V.mem z U) w sharpEMCondensationProbe →
      V.Ordinal i → V.mem i U → relativeLast V (sharpMarkedDefBase V A) i K → V.mem x U →
      (sharpClassSat V.mem (fun z => V.mem z U) (push x (push i w)) φ ↔ V.mem x K) := by
  refine ⟨sharpEMLevelMember,?_⟩
  intro A w r U i K x G tr wu probe oi iu level _
  obtain ⟨ku,test⟩ := sharp_actual_em_probe_level G tr wu probe oi iu level
  have slots (Y : V.obj) :
      push Y (push x (push i w)) ∘ push 0 (fun n => n+2) = push Y (push i w) := by
    funext n
    cases n <;> rfl
  unfold sharpEMLevelMember
  simp only [sharp_sat_exist_class,sharp_sat_and_class,sharp_class_rename,slots]
  exact ⟨fun ⟨Y,yu,h,xy⟩ => (test Y yu).mp h ▸ (show V.mem x Y from xy),
    fun xk => ⟨K,ku,(test K ku).mpr rfl,xk⟩⟩

/-- Compare the adherent level through a later tail cut. Both inclusions
and every ordinary formula are preserved, without defining H internally. -/
theorem sharp_actual_em_level_elementary (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (ht : sharpEMAdherent V H t) (level : relativeLast V (sharpMarkedDefBase V A) t U) :
    classElementary V.mem (fun z => V.mem z U) (sharpLiteralConstructible V A) := by
  have ot : V.Ordinal t := ht.elim (fun h => (tail.ord _ h).1) And.left
  obtain ⟨j,hj,tj⟩ := sharp_actual_em_receiver_cofinal og tail.blocks t ot
  obtain ⟨oj,gj⟩ := tail.ord _ hj
  have ground := sharp_actual_em_tail_ground og ag tail
  obtain ⟨X,x,elem⟩ := ground.cuts j hj (ground.limits _ hj) (fun _ za => oj.1 _ gj _ (ag _ za))
  obtain ⟨_,_,_,_,f,full⟩ := sharp_actual_em_cut_frame ot level
  obtain ⟨_,_,_,_,g,_⟩ := sharp_actual_em_cut_frame oj x
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  have cl := sharp_actual_em_adherent_return G og ag tail ht (.inl hj) f g tj
  have read := (sharp_actual_em_negative_closed_iff G f g tj).mp cl
  have mid := sharp_actual_em_pairwise_elementary (sharp_actual_em_cut_sub f g tj) f.2 g.2
    (fun c a cc am => read c a cc ((full a).mpr am))
  exact ⟨fun z zu => elem.1 _ (mid.1 z zu),
    fun s su φ => (mid.2 s su φ).trans (elem.2 s (fun n => mid.1 _ (su n)) φ)⟩

/-- The padded stock and all eight edges work at every adherent cap.
The canonical parser rank constructed in the cap suffices to evaluate
the old probe, which does not itself take the rank as a parameter. -/
theorem sharp_actual_em_level_probe {X : V.obj} (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (ht : sharpEMAdherent V H t) (level : relativeLast V (sharpMarkedDefBase V A) t X)
    (p : V.Product V.omega V.omega P) (stock : sharpEMPaddedCodes V P (w 0))
    (G : SharpEMGrammarAt V A w r) :
    V.isTrans X ∧ (∀ n, V.mem (w n) X) ∧
      sharpClassSat V.mem (fun z => V.mem z X) w sharpEMCondensationProbe := by
  obtain ⟨ot,gt⟩ := ht.elim (tail.ord _) (sharp_actual_em_accum_ord tail)
  have lim := ht.elim (sharp_actual_em_forcing_tail_limit ag tail) sharp_actual_em_accum_limit
  obtain ⟨tr,ax,sub,_⟩ := sharp_actual_em_history_mark ag ot gt level
  have wx := sub _ (ht.elim (sharp_actual_em_inner_limits_omega tail) (fun h => h.2.1))
  have slots := sharp_actual_em_limit_slots ot lim level wx ax p stock G
  obtain ⟨L,g',lx⟩ := sharp_actual_em_limit_rank ot lim level wx p stock G
  have elem := sharp_actual_em_level_elementary og ag tail ht level
  exact ⟨tr,slots,(elem.2 w slots _).mpr
    (sharp_actual_em_old_probe g' (fun n => elem.1 _ (slots n)) (elem.1 _ lx))⟩

end IU13B2.Dyadic.InternalTree.Loom

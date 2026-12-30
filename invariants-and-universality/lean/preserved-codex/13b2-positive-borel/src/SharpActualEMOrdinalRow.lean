import SharpActualEMOrdinaryTransfer

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel

namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {Par U W : V.obj}

/-- The actual terminal table reads a pushed ordinary code at its
original assignment. All pushes agree on every external slot. -/
theorem sharp_em_ordinary_terminal {G : SharpEMDecoder V}
    {E D I S R c g x : V.obj} {f : Formula}
    (J : SharpEMReads G U Par E D I S R W) (cert : SharpEMOrdinaryCode G f c)
    (gm : V.Map g V.omega U) (xu : V.mem x U) :
    V.atPair R (V.ordered c g) x ↔ sharpClassSat V.mem (fun z => V.mem z U)
      (push x (fun n => V.app g (sharpTag V n))) f := by
  have pushRead (b : V.obj) (bm : V.Map b V.omega U) (pu : sharpAssignmentPush V g b x) :
      V.atPair S c b ↔ sharpClassSat V.mem (fun z => V.mem z U)
        (push x (fun n => V.app g (sharpTag V n))) f := by
    have eq : (fun n => V.app b (sharpTag V n)) = push x (fun n => V.app g (sharpTag V n)) := by
      funext n
      cases n with
      | zero => exact map_at bm pu.1
      | succ n =>
        have nn := emCompiler_sharp_tag_natural V n
        exact map_at bm (pu.2 _ _ _ nn rfl (gm.2 _ nn).2)
    rw [sharp_actual_em_ordinary_sound J cert b bm,eq]
  rw [J.inst _ _ _ (sharp_actual_em_ordinary_valid cert) gm xu]
  constructor
  · rintro ⟨b,bm,pu,h⟩
    exact (pushRead b bm pu).mp h
  · intro h
    obtain ⟨b,bm,pu⟩ := sharp_assignment_push_exists xu gm
    exact ⟨b,bm,pu,(pushRead b bm pu).mpr h⟩

/-- The genuine Def successor contains the row of every ordinary
formula evaluated over U, with the actual pushed assignment. -/
theorem sharp_em_ordinary_def_row (step : sharpLiteralMarkedDef V Par U W)
    (f : Formula) {g : V.obj} (gm : V.Map g V.omega U) :
    ∃ B, V.mem B W ∧ ∀ x, V.mem x B ↔ V.mem x U ∧
      sharpClassSat V.mem (fun z => V.mem z U) (push x (fun n => V.app g (sharpTag V n))) f := by
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  obtain ⟨E,D,I,S,R,W',J⟩ := sharp_actual_em_literal_rows G U Par
  obtain ⟨_,_,unique⟩ := sharp_literal_marked_def_exists_unique V Par U
  have same : W = W' := (unique _ step).trans (unique _ J.literal).symm
  subst W
  obtain ⟨c,cert⟩ := sharp_actual_em_ordinary_coverage G f
  have nd : V.mem (V.ordered c g) D :=
    (J.nodes _).mpr ⟨c,g,sharp_actual_em_ordinary_valid cert,(J.env _).mpr gm,rfl⟩
  obtain ⟨B,rb⟩ := V.cut U (push R (V.env (V.ordered c g)))
    (fun s => V.atPair (s 1) (s 2) (s 0)) (by int16410)
  change ∀ x, V.mem x B ↔ V.mem x U ∧ V.atPair R (V.ordered c g) x at rb
  exact ⟨B,(J.collect _).mpr ⟨_,nd,rb⟩,
    fun x => (rb x).trans (and_congr_right fun xu => sharp_em_ordinary_terminal J cert gm xu)⟩

theorem sharp_em_constant_assignment {a : V.obj} (au : V.mem a U) :
    ∃ g, V.Map g V.omega U ∧ ∀ n, V.mem n V.omega → V.app g n = a := by
  obtain ⟨g,rel⟩ := V.relate V.omega U (V.env a) (fun s => s 1 = s 2) (by int16410)
  change V.Rel V.omega U g (fun _ x => x = a) at rel
  exact ⟨g,rel.map (fun _ _ => ⟨a,au,rfl,fun _ _ h => h⟩)⟩

/-- The row for membership in a constant recovers the whole element
of a transitive stage. -/
theorem sharp_em_marked_def_base_contains_transitive
    (step : sharpMarkedDefBase V Par U W) (t : V.isTrans U) : V.sub U W := by
  intro a au
  rcases step with ⟨rfl,_⟩|⟨_,st⟩
  · exact (V.laws.empty_spec _ au).elim
  obtain ⟨g,gm,read⟩ := sharp_em_constant_assignment au
  obtain ⟨B,bw,rb⟩ := sharp_em_ordinary_def_row st (.mem 0 1) gm
  have eq : B = a := by
    apply V.laws.ext
    intro x
    refine (rb x).trans ?_
    change (V.mem x U ∧ V.mem x (V.app g V.empty)) ↔ V.mem x a
    rw [read _ V.laws.infinity.1.1]
    exact ⟨And.right,fun xa => ⟨t _ au _ xa,xa⟩⟩
  exact eq ▸ bw

def sharpEMOrdAnd (p q : Formula) : Formula := .imp (.imp p (.imp q .bot)) .bot
def sharpEMOrdOr (p q : Formula) : Formula := .imp (.imp p .bot) q

def sharpEMBoundedOrd : Formula :=
  sharpEMOrdAnd (.all (.all (.imp (.mem 1 2) (.imp (.mem 0 1) (.mem 0 2)))))
    (sharpEMOrdAnd
      (.all (.all (.all (.imp (.mem 2 3) (.imp (.mem 1 2) (.imp (.mem 0 1) (.mem 0 2)))))))
      (.all (.all (.imp (.mem 1 2) (.imp (.mem 0 2)
        (sharpEMOrdOr (.eq 1 0) (sharpEMOrdOr (.mem 1 0) (.mem 0 1))))))))

theorem sharp_em_bounded_ord_truth (t : V.isTrans U) {x : V.obj} (xu : V.mem x U)
    (s : Nat → V.obj) :
    sharpClassSat V.mem (fun y => V.mem y U) (push x s) sharpEMBoundedOrd ↔ V.Ordinal x := by
  classical
  simp only [sharpEMBoundedOrd,sharpEMOrdAnd,sharpEMOrdOr,sharpClassSat,push]
  have dneg (p : Prop) : (¬¬ p) ↔ p := ⟨Classical.byContradiction,fun h k => k h⟩
  simp only [imp_false,not_imp,dneg]
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨?_,?_,?_⟩
    · intro y yx z zy
      exact a y (t _ xu _ yx) z (t _ (t _ xu _ yx) _ zy) yx zy
    · intro y yx z zy w wz
      exact b y (t _ xu _ yx) z (t _ (t _ xu _ yx) _ zy)
        w (t _ (t _ (t _ xu _ yx) _ zy) _ wz) yx zy wz
    · intro y z yx zx
      by_cases eq : y = z
      · exact .inl eq
      by_cases yz : V.mem y z
      · exact .inr (.inl yz)
      · exact .inr (.inr (c y (t _ xu _ yx) z (t _ xu _ zx) yx zx eq yz))
  · intro o
    refine ⟨?_,?_,?_⟩
    · exact fun y _ z _ yx zy => o.1 _ yx _ zy
    · exact fun y _ z _ w _ yx zy wz => o.2.1 _ yx _ zy _ wz
    · intro y _ z _ yx zx eq yz
      rcases o.2.2 _ _ yx zx with d|d|d
      · exact (eq d).elim
      · exact (yz d).elim
      · exact d

theorem sharp_em_marked_def_ordinal_segment (step : sharpMarkedDefBase V Par U W)
    (t : V.isTrans U) :
    ∃ B, V.mem B W ∧ ∀ x, V.mem x B ↔ V.mem x U ∧ V.Ordinal x := by
  rcases step with ⟨rfl,rfl⟩|⟨ne,st⟩
  · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
      fun x => ⟨fun h => ((V.laws.empty_spec _ h).elim),fun h => h.1⟩⟩
  have nonempty : ∃ a, V.mem a U := Classical.byContradiction fun h =>
    ne (V.laws.ext _ _ fun x => ⟨fun hx => (h ⟨x,hx⟩).elim,fun hx => (V.laws.empty_spec _ hx).elim⟩)
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨g,gm,_⟩ := sharp_em_constant_assignment ha
  obtain ⟨B,b,rb⟩ := sharp_em_ordinary_def_row st sharpEMBoundedOrd gm
  exact ⟨B,b,fun x => (rb x).trans (and_congr_right fun xu => sharp_em_bounded_ord_truth t xu _)⟩
end IU13B2.Dyadic.InternalTree.Loom

import SharpOrdinaryTarski
import SharpMarkedTransitive
import SharpGroundRankCoverage
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U Par W : V.obj}

theorem sharp_ordinary_def_row (step : sharpLiteralMarkedDef V Par U W)
    (f : Formula) {g : V.obj} (gmap : V.Map g V.omega U) :
    ∃ B, V.mem B W ∧ ∀ x, V.mem x B ↔ V.mem x U ∧
      sharpClassSat V.mem (fun x => V.mem x U) (push x (sharpExternalEnv V g)) f := by
  obtain ⟨P,G,Entry,W',syn,real,env,input,endRows⟩ := sharp_native_parser_frame V U Par
  obtain ⟨z,_,uniq⟩ := sharp_literal_marked_def_exists_unique V Par U
  have eq := (uniq W step).trans (uniq W' real).symm
  subst W
  have gE := (env _).mpr gmap
  obtain ⟨c,hc,tarski⟩ := sharp_ordinary_tarski G syn 0 f
  let d := V.ordered c g
  have hd := (G.nodes _).mpr ⟨c,g,hc,gE,rfl⟩
  obtain ⟨B,rb⟩ := V.cut U (push Entry (push d (V.env G.S)))
    (fun s => ∃ j, V.atPair (s 1) (V.ordered (s 2) (s 0)) j ∧ V.mem j (s 3))
    (by
      apply D.some
      apply D.both
      · change V.D (fun s => V.atPair (s 2) (V.ordered (s 3) (s 1)) (s 0))
        have defn : V.D (fun s => ∃ p, p = V.ordered (s 3) (s 1) ∧ V.atPair (s 2) p (s 0)) :=
          D.some (D.both (D.orderedEq V 0 4 2) (D.atPair V 3 0 1))
        exact D.congr defn (fun s => ⟨fun ⟨_,e,h⟩ => e ▸ h,fun h => ⟨_,rfl,h⟩⟩)
      · exact D.atom V 0 4)
  change ∀ x, V.mem x B ↔ V.mem x U ∧ ∃ j, V.atPair Entry (V.ordered d x) j ∧ V.mem j G.S at rb
  refine ⟨B,(endRows B).mpr ⟨d,hd,rb⟩,fun x => ?_⟩
  refine (rb x).trans (and_congr_right fun xu => ?_)
  obtain ⟨t,tE,hp⟩ := G.closure g x gE xu
  exact (sharp_row_read_after_push G input hc gE tE xu hp).trans
    ((tarski t tE).trans (by rw [sharp_external_env_push V gmap (G.env _ tE) hp]))

def sharpOrdAnd (p q : Formula) : Formula := .imp (.imp p (.imp q .bot)) .bot
def sharpOrdOr (p q : Formula) : Formula := .imp (.imp p .bot) q

def sharpBoundedOrd : Formula :=
  sharpOrdAnd (.all (.all (.imp (.mem 1 2) (.imp (.mem 0 1) (.mem 0 2)))))
    (sharpOrdAnd
      (.all (.all (.all (.imp (.mem 2 3) (.imp (.mem 1 2) (.imp (.mem 0 1) (.mem 0 2)))))))
      (.all (.all (.imp (.mem 1 2) (.imp (.mem 0 2)
        (sharpOrdOr (.eq 1 0) (sharpOrdOr (.mem 1 0) (.mem 0 1))))))))

theorem sharp_bounded_ord_truth (t : V.isTrans U) {x : V.obj} (xu : V.mem x U)
    (s : Nat → V.obj) :
    sharpClassSat V.mem (fun y => V.mem y U) (push x s) sharpBoundedOrd ↔ V.Ordinal x := by
  classical
  simp only [sharpBoundedOrd,sharpOrdAnd,sharpOrdOr,sharpClassSat,push]
  simp only [imp_false,not_imp,not_not]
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

theorem sharp_marked_def_ordinal_segment (step : sharpMarkedDefBase V Par U W)
    (t : V.isTrans U) :
    ∃ B, V.mem B W ∧ ∀ x, V.mem x B ↔ V.mem x U ∧ V.Ordinal x := by
  rcases step with ⟨rfl,rfl⟩|⟨ne,st⟩
  · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
      fun x => ⟨fun h => ((V.laws.empty_spec _ h).elim),fun h => h.1⟩⟩
  have nonempty : ∃ a, V.mem a U := Classical.byContradiction fun h =>
    ne (V.laws.ext _ _ fun x => ⟨fun hx => (h ⟨x,hx⟩).elim,fun hx => (V.laws.empty_spec _ hx).elim⟩)
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨g,gm,_⟩ := sharp_constant_assignment V ha
  obtain ⟨B,b,rb⟩ := sharp_ordinary_def_row st sharpBoundedOrd gm
  exact ⟨B,b,fun x => (rb x).trans (and_congr_right fun xu => sharp_bounded_ord_truth t xu _)⟩
end IU13B2.Dyadic.InternalTree.Loom

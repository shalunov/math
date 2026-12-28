import SharpMarkedFormulaDefinable
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpWitnessAt (V : ZFCModel.{0}) (f : Formula) (p g a : V.obj) : Prop :=
  ∃ A, relativeLast V (sharpPackedMarkedStepBase V p) a A ∧
    ∃ x, V.mem x A ∧ sharpDefSat V 2 (push (.slot 0) (fun n => .graph 1 n))
      (push x (push g (V.env p))) f

def sharpLeastWitnessAt (V : ZFCModel.{0}) (f : Formula) (p g a : V.obj) : Prop :=
  V.Ordinal a ∧ sharpWitnessAt V f p g a ∧ ∀ b, V.mem b a → ¬ sharpWitnessAt V f p g b

theorem sharp_coded_witness_env_eq (V : ZFCModel.{0}) (f : Formula)
    (p g x : Nat) (s : Nat → V.obj) :
    sharpDefSat V p (push (.slot x) (fun n => .graph g n)) s f ↔
      sharpDefSat V 2 (push (.slot 0) (fun n => .graph 1 n))
        (push (s x) (push (s g) (V.env (s p)))) f := by
  let q := push (s x) (push (s g) (V.env (s p)))
  have h : ∀ (u v : Nat → V.obj) (a b : Nat → SharpArg) (i j : Nat),
      u i = v j → (∀ n y, (a n).read V u y ↔ (b n).read V v y) →
      (sharpDefSat V i a u f ↔ sharpDefSat V j b v f) := by
    induction f with
    | eq k l =>
      intro u v a b i j eq ha
      simp only [sharpDefSat,ha]
    | mem k l =>
      intro u v a b i j eq ha
      simp only [sharpDefSat,ha]
    | bot => intros; rfl
    | imp r t hr ht =>
      intro u v a b i j eq ha
      exact imp_congr (hr _ _ _ _ _ _ eq ha) (ht _ _ _ _ _ _ eq ha)
    | all r hr =>
      intro u v a b i j eq ha
      simp only [sharpDefSat]
      apply forall_congr'
      intro z
      apply imp_congr (eq ▸ Iff.rfl)
      apply hr (push z u) (push z v) _ _ (i+1) (j+1) eq
      intro n y
      cases n with
      | zero => rfl
      | succ n => exact (sharp_arg_shift_read _ _ _ _).trans ((ha _ _).trans
          (sharp_arg_shift_read _ _ _ _).symm)
  apply h s q _ _ _ _ rfl
  intro n y
  cases n <;> rfl

theorem sharp_witness_at_def (V : ZFCModel.{0}) (f : Formula) (p g a : Nat) :
    V.D (fun s => sharpWitnessAt V f (s p) (s g) (s a)) := by
  unfold sharpWitnessAt
  apply D.some
  apply D.both (relative_last_parameter_definable (sharp_packed_marked_step_base_definable V)
    (p+1) (a+1) 0)
  apply D.some
  apply D.both (D.atom V 0 1)
  exact D.congr (sharp_coded_witness_formula_def V (p+2) (g+2) 0 f)
    (sharp_coded_witness_env_eq V f (p+2) (g+2) 0)

theorem sharp_least_witness_at_def (V : ZFCModel.{0}) (f : Formula) (p g a : Nat) :
    V.D (fun s => sharpLeastWitnessAt V f (s p) (s g) (s a)) := by
  unfold sharpLeastWitnessAt
  refine (dRankOrdinal V a).both ((sharp_witness_at_def V f p g a).both ?_)
  exact D.every ((D.atom V 0 (a+1)).imp (sharp_witness_at_def V f (p+1) (g+1) 0).neg)

theorem sharp_least_witness_at {f : Formula} {p g a : V.obj} (oa : V.Ordinal a)
    (h : sharpWitnessAt V f p g a) :
    ∃ b, sharpLeastWitnessAt V f p g b := by
  obtain ⟨F,ff⟩ := V.cut (V.succ a) (push p (V.env g)) (fun s => sharpWitnessAt V f (s 1) (s 2) (s 0))
    (sharp_witness_at_def V f 1 2 0)
  change ∀ i, V.mem i F ↔ V.mem i (V.succ a) ∧ sharpWitnessAt V f p g i at ff
  obtain ⟨b,bF,min⟩ := V.laws.foundation F (nonempty_set ((ff _).mpr
    ⟨(V.mem_succ _ _).mpr (.inr rfl),h⟩))
  obtain ⟨ba,haveb⟩ := (ff b).mp bF
  refine ⟨b,ord_mem (sharp_succ_ordinal oa) ba,haveb,?_⟩
  exact fun i hi yes => min i hi ((ff _).mpr ⟨(sharp_succ_ordinal oa).1 _ ba _ hi,yes⟩)

theorem sharp_least_witness_at_unique {f : Formula} {p g a b : V.obj}
    (ha : sharpLeastWitnessAt V f p g a) (hb : sharpLeastWitnessAt V f p g b) : a = b := by
  rcases sharp_ordinal_trichotomy ha.1 hb.1 with e|e|e
  · exact e
  · exact (hb.2.2 _ e ha.2.1).elim
  · exact (ha.2.2 _ e hb.2.1).elim

theorem sharp_marked_one_formula_witness_bound (V : ZFCModel.{0}) (Par U : V.obj) (f : Formula) :
    ∃ a A, V.Ordinal a ∧ relativeLast V (sharpMarkedDefBase V Par) a A ∧
      ∀ g, V.Map g V.omega U →
        (∃ x, sharpLiteralConstructible V Par x ∧
          sharpClassSat V.mem (sharpLiteralConstructible V Par) (push x (sharpExternalEnv V g)) f) →
        ∃ x, V.mem x A ∧ sharpClassSat V.mem (sharpLiteralConstructible V Par)
          (push x (sharpExternalEnv V g)) f := by
  obtain ⟨p,compat⟩ := sharp_true_packed_marked_step V Par
  have same : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V Par :=
    funext fun x => funext fun y => propext (compat x y)
  have classEq : sharpPackedConstructible V p = sharpLiteralConstructible V Par := by
    funext x
    apply propext
    unfold sharpPackedConstructible sharpLiteralConstructible
    rw [same]
  obtain ⟨E,rE⟩ := V.map_space V.omega U
  obtain ⟨K,rK⟩ := V.cut E (V.env p)
    (fun s => ∃ a, sharpLeastWitnessAt V f (s 1) (s 0) a)
    (D.some (sharp_least_witness_at_def V f 2 1 0))
  change ∀ g, V.mem g K ↔ V.mem g E ∧ ∃ a, sharpLeastWitnessAt V f p g a at rK
  obtain ⟨φ,sem⟩ := sharp_least_witness_at_def V f 2 1 0
  have sem' (g a : V.obj) :
      φ.holds V.mem (push a (push g (V.env p))) ↔ sharpLeastWitnessAt V f p g a :=
    sem (push a (push g (V.env p)))
  obtain ⟨R,rr⟩ := V.laws.replacement φ (V.env p) K (fun g hg => by
    obtain ⟨_,a,h⟩ := (rK g).mp hg
    exact ⟨a,(sem' _ _).mpr h,fun b hb => sharp_least_witness_at_unique ((sem' _ _).mp hb) h⟩)
  have read (a : V.obj) : V.mem a R ↔ ∃ g, V.mem g K ∧ sharpLeastWitnessAt V f p g a :=
    (rr a).trans (exists_congr fun g => and_congr_right fun _ => sem' g a)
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
  rintro g gm ⟨x,⟨i,B,oi,ri,xi⟩,hx⟩
  have eq := sharp_coded_witness_formula_agrees V (p := p) (x := x) gm f
  rw [classEq] at eq
  have old : sharpWitnessAt V f p g i := ⟨B,same.symm ▸ ri,x,xi,eq.mpr hx⟩
  obtain ⟨j,oj,hj,least⟩ := sharp_least_witness_at oi old
  have gK := (rK _).mpr ⟨(rE _).mpr gm,j,oj,hj,least⟩
  have jR := (read _).mpr ⟨g,gK,oj,hj,least⟩
  have ja : V.mem j a := by
    rcases sharp_ordinal_trichotomy oj oSup with e|e|e
    · exact (V.mem_succ _ _).mpr (.inr e)
    · exact (V.mem_succ _ _).mpr (.inl e)
    · exact (not_self ((V.laws.union_spec R sup).mpr ⟨j,jR,e⟩)).elim
  obtain ⟨J,rJ,y,yJ,yf⟩ := hj
  have yA := sharp_marked_last_monotone oj oa (same ▸ rJ) hA (.inr ja) _ yJ
  have eq' := sharp_coded_witness_formula_agrees V (p := p) (x := y) gm f
  rw [classEq] at eq'
  exact ⟨y,yA,eq'.mp yf⟩
end IU13B2.Dyadic.InternalTree.Loom

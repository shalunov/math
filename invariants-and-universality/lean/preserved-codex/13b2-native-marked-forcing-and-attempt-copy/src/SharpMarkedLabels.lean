import SharpMarkedLabelSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B : V.obj}

def sharpMarkedChecked (V : ZFCModel.{0}) (B C x : V.obj) : Prop :=
  ∃ T u, sharpLiteralConstructible V B T ∧ Labels V C T ∧ V.atPair T x u

def sharpFTableFor : Formula :=
  sharpFAnd (sharpRename (push 2 (fun _ => 0)) sharpFLabels) (sharpFEx (sharpBAtPair 1 2 0).compile)

theorem sharp_sat_table_for (s : Nat → V.obj) (sc : ∀ n, sharpLiteralConstructible V B (s n)) :
    sharpSat V B s sharpFTableFor ↔ Labels V (s 2) (s 0) ∧ ∃ u, V.atPair (s 0) (s 1) u := by
  unfold sharpFTableFor
  rw [sharp_sat_and]
  refine and_congr ((sharp_class_rename _ _ _ _ _).trans (sharp_sat_labels _ (fun n => sc _))) ?_
  rw [sharp_sat_exist]
  exact ⟨fun ⟨u,uc,h⟩ => ⟨u,(sharp_sat_label_entry _ _ _ _ (sharp_marked_push_in sc uc)).mp h⟩,
    fun ⟨u,h⟩ => by
      have uc := (sharp_marked_atPair_fields (sc 0) h).2
      exact ⟨u,uc,(sharp_sat_label_entry _ _ _ _ (sharp_marked_push_in sc uc)).mpr h⟩⟩

theorem sharp_marked_label_family {C x : V.obj}
    (cc : sharpLiteralConstructible V B C) (xc : sharpLiteralConstructible V B x)
    (child : ∀ y, V.mem y x → sharpMarkedChecked V B C y) :
    ∃ T, sharpLiteralConstructible V B T ∧ Labels V C T ∧ ∀ y, V.mem y x → ∃ u, V.atPair T y u := by
  obtain ⟨a,U,oa,hU,xU,cU⟩ := sharp_marked_two_members xc cc
  have trans := sharp_marked_stage_transitive oa hU
  have tr := sharp_literal_constructible_transitive V B
  obtain ⟨j,W,oj,hW,bank⟩ := sharp_marked_one_formula_witness_bound V B U sharpFTableFor
  have wc := sharp_marked_stage_is_member oj hW
  have bounded (y : V.obj) (yx : V.mem y x) :
      ∃ T, V.mem T W ∧ Labels V C T ∧ ∃ u, V.atPair T y u := by
    have yc := tr _ _ xc yx
    let w := push y (V.env C)
    obtain ⟨g,gm,gw⟩ := sharp_pad_finite_values cU (sharpFreeBound sharpFTableFor) w
      (fun i _ => by cases i with | zero => exact trans _ xU _ yx | succ i => exact cU)
    have test (T : V.obj) (tc : sharpLiteralConstructible V B T) :
        sharpSat V B (push T (sharpExternalEnv V g)) sharpFTableFor ↔
          Labels V C T ∧ ∃ u, V.atPair T y u := by
      refine (sharp_finite_free_vars V.mem (sharpLiteralConstructible V B) sharpFTableFor (push T (sharpExternalEnv V g)) (push T w)
        (fun i hi => by cases i with | zero => rfl | succ i => exact gw i (by omega))).trans ?_
      exact sharp_sat_table_for _ (sharp_marked_push_in
        (sharp_marked_push_in (fun _ => cc) yc) tc)
    obtain ⟨T,u,tc,ht,e⟩ := child y yx
    obtain ⟨D,dw,hd⟩ := bank g gm ⟨T,tc,(test T tc).mpr ⟨ht,u,e⟩⟩
    exact ⟨D,dw,(test D (tr _ _ wc dw)).mp hd⟩
  let pred := sharpRename (push 1 (fun _ => 0)) sharpFLabels
  obtain ⟨K,kc,rk⟩ := sharp_marked_separation V B W wc pred (V.env C) (fun _ _ => cc)
  have kr (x : V.obj) : V.mem x K ↔ V.mem x W ∧ Labels V C x := by
    exact (rk x).trans (and_congr_right fun xw =>
      (sharp_class_rename _ _ _ _ _).trans
        (sharp_sat_labels _ (fun n => by
          cases n with | zero => exact cc | succ n => exact tr _ _ wc xw)))
  let T := V.sUnion K
  have tc := sharp_marked_union kc
  have lift (Q : V.obj) (qk : V.mem Q K) {y u : V.obj} (e : V.atPair Q y u) : V.atPair T y u :=
    (V.laws.union_spec _ _).mpr ⟨Q,qk,e⟩
  have tL : Labels V C T := by
    intro y u e
    obtain ⟨D,dk,ed⟩ := (V.laws.union_spec _ _).mp e
    obtain ⟨f,h⟩ := ((kr D).mp dk).2 y u ed
    refine ⟨?_,?_⟩
    · intro b by'
      obtain ⟨v,bd,hv⟩ := f b by'
      exact ⟨v,lift D dk bd,hv⟩
    · intro v p ep
      obtain ⟨b,by',bd⟩ := h v p ep
      exact ⟨b,by',lift D dk bd⟩
  refine ⟨T,tc,tL,fun y yx => ?_⟩
  obtain ⟨D,dw,dl,u,e⟩ := bounded y yx
  exact ⟨u,lift D ((kr D).mpr ⟨dw,dl⟩) e⟩

theorem sharp_marked_label_parent {C x : V.obj}
    (cc : sharpLiteralConstructible V B C) (xc : sharpLiteralConstructible V B x)
    (child : ∀ y, V.mem y x → sharpMarkedChecked V B C y) : sharpMarkedChecked V B C x := by
  obtain ⟨T,tc,ht,all⟩ := sharp_marked_label_family cc xc child
  obtain ⟨Y,yc,ry⟩ := sharp_marked_restricted_range xc tc
  obtain ⟨u,uc,ru⟩ := sharp_marked_actual_product yc cc
  let F := V.adjoin T (V.ordered x u)
  have fc : sharpLiteralConstructible V B F := sharp_marked_insert tc (sharp_marked_ordered xc uc)
  have up {y v : V.obj} (h : V.atPair T y v) : V.atPair F y v :=
    (adjoin_iff V _ _ _).mpr (.inl h)
  refine ⟨F,u,fc,?_,(adjoin_iff V _ _ _).mpr (.inr rfl)⟩
  intro a b h
  rcases (adjoin_iff V _ _ _).mp h with old|new
  · obtain ⟨p,q⟩ := ht _ _ old
    exact ⟨fun y e => by obtain ⟨v,yv,z⟩ := p y e; exact ⟨v,up yv,z⟩,
      fun v r e => by obtain ⟨y,yx,yv⟩ := q v r e; exact ⟨y,yx,up yv⟩⟩
  · obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) new
    refine ⟨?_,?_⟩
    · intro y yx
      obtain ⟨v,yv⟩ := all y yx
      exact ⟨v,up yv,fun p pc => (product_entry ru v p).mpr ⟨(ry v).mpr ⟨y,yx,yv⟩,pc⟩⟩
    · intro v p e
      obtain ⟨y,yx,yv⟩ := (ry v).mp ((product_entry ru v p).mp e).1
      exact ⟨y,yx,up yv⟩

theorem sharp_marked_original_table_total {C x : V.obj}
    (cc : sharpLiteralConstructible V B C) (xc : sharpLiteralConstructible V B x) :
    sharpMarkedChecked V B C x := by
  obtain ⟨a,U,oa,hU,xU,_⟩ := sharp_marked_two_members xc cc
  have trans := sharp_marked_stage_transitive oa hU
  have uc := sharp_marked_stage_is_member oa hU
  obtain ⟨p,compat⟩ := sharp_true_packed_marked_step V B
  have same : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V B :=
    funext fun x => funext fun y => propext (compat x y)
  have ce : sharpPackedConstructible V p = sharpLiteralConstructible V B := by
    funext x
    apply propext
    unfold sharpPackedConstructible sharpLiteralConstructible
    rw [same]
  obtain ⟨Bad,rBad⟩ := V.cut U (push C (V.env p))
    (fun s => ¬ ∃ T u, sharpPackedConstructible V (s 2) T ∧
      Labels V (s 1) T ∧ V.atPair T (s 0) u)
    ((D.some (D.some ((sharp_packed_constructible_definable V 4 1).both
      ((dLabels V 3 1).both (D.atPair V 1 2 0))))).neg)
  change ∀ y, V.mem y Bad ↔ V.mem y U ∧ ¬ ∃ T u, sharpPackedConstructible V p T ∧
    Labels V C T ∧ V.atPair T y u at rBad
  rw [ce] at rBad
  change ∀ y, V.mem y Bad ↔ V.mem y U ∧ ¬ sharpMarkedChecked V B C y at rBad
  have yes : sharpMarkedChecked V B C x := by
    apply Classical.byContradiction
    intro fail
    obtain ⟨y,yb,min⟩ := V.laws.foundation Bad (nonempty_set ((rBad x).mpr ⟨xU,fail⟩))
    obtain ⟨yu,no⟩ := (rBad y).mp yb
    apply no
    apply sharp_marked_label_parent cc (sharp_literal_constructible_transitive V B _ _ uc yu)
    intro z zy
    exact Classical.byContradiction fun hz => min z zy ((rBad z).mpr ⟨trans y yu z zy,hz⟩)
  exact yes



theorem sharp_marked_labels_total {C x : V.obj}
    (cc : sharpLiteralConstructible V B C) (xc : sharpLiteralConstructible V B x) :
    ∃ u, sharpLiteralConstructible V B u ∧ Checked V C x u := by
  obtain ⟨T,u,tc,ht,hit⟩ := sharp_marked_original_table_total cc xc
  exact ⟨u,(sharp_marked_atPair_fields tc hit).2,T,ht,hit⟩

end IU13B2.Dyadic.InternalTree.Loom

import SharpActualEMTailClosed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop}

/-- Strengthen the existing inner padding construction by retaining
the value on every unused coordinate. -/
theorem sharp_actual_em_inner_constant_pad (Z : SharpActualInnerZF V I) {U n f z : V.obj}
    (uc : I U) (fc : I f) (hz : V.mem z U) (hn : V.mem n V.omega) (mf : V.Map f n U) :
    ∃ r, I r ∧ V.Map r V.omega U ∧ (∀ i, V.mem i V.omega → ¬ V.mem i n → V.app r i = z) ∧ sharpAssignmentAgree V n f r := by
  have oc := Z.ordinals _ V.omega_ord
  have nc := Z.ordinals _ (ord_mem V.omega_ord hn)
  have zc := Z.transitive _ _ uc hz
  obtain ⟨P,pc,pr⟩ := sharp_inner_product Z oc uc
  let w := push V.omega (push U (push n (push z (V.env f))))
  have wc (i : Nat) : I (w i) := by
    rcases i with _|_|_|_|i
    · exact oc
    · exact uc
    · exact nc
    · exact zc
    · exact fc
  obtain ⟨r,rc,hr⟩ := sharp_inner_bounded_separation Z pc sharpBPadRow w wc
  have eq (t : V.obj) : V.mem t r ↔ ∃ i y, V.mem i V.omega ∧ V.mem y U ∧
      t = V.ordered i y ∧ ((V.mem i n ∧ V.atPair f i y) ∨ (¬ V.mem i n ∧ y = z)) := by
    rw [hr]
    have one : sharpBPadRow.sat V (push t w) ↔ ∃ i y, V.mem i V.omega ∧ V.mem y U ∧
        t = V.ordered i y ∧ ((V.mem i n ∧ V.atPair f i y) ∨ (¬ V.mem i n ∧ y = z)) := by
      unfold sharpBPadRow
      simp only [SharpBoundedFormula.sat_someMem,SharpBoundedFormula.sat_and,sharp_bordered_sat,
        SharpBoundedFormula.sat_or,sharp_bat_pair_sat,SharpBoundedFormula.sat,SharpBoundedFormula.not]
      exact ⟨fun ⟨i,hi,y,yu,e,h⟩ => ⟨i,y,hi,yu,e,h⟩,
        fun ⟨i,y,hi,yu,e,h⟩ => ⟨i,hi,y,yu,e,h⟩⟩
    rw [one]
    exact ⟨And.right,fun ⟨i,y,ih,yu,e,h⟩ => ⟨(pr _).mpr ⟨i,y,ih,yu,e⟩,i,y,ih,yu,e,h⟩⟩
  obtain ⟨F,rel⟩ := V.relate V.omega U (push n (push z (V.env f)))
    (fun s => (V.mem (s 0) (s 2) ∧ V.atPair (s 4) (s 0) (s 1)) ∨
      (¬ V.mem (s 0) (s 2) ∧ s 1 = s 3)) (by int16410)
  change V.Rel V.omega U F (fun i y => (V.mem i n ∧ V.atPair f i y) ∨ (¬ V.mem i n ∧ y = z)) at rel
  have same : r = F := V.laws.ext _ _ fun t => (eq t).trans
    ⟨fun h => by obtain ⟨i,y,hi,hy,e,h⟩ := h; exact e.symm ▸ (rel.2 i y hi hy).mpr h,
      fun h => by
        obtain ⟨i,y,hi,hy,e⟩ := rel.1 _ h
        have edge : V.mem (V.ordered i y) F := e ▸ h
        exact ⟨i,y,hi,hy,e,(rel.2 _ _ hi hy).mp edge⟩⟩
  obtain ⟨mr,_⟩ := rel.map (fun i _ => by
    by_cases hi : V.mem i n
    · refine ⟨_,(mf.2 i hi).1,.inl ⟨hi,(mf.2 i hi).2⟩,?_⟩
      rintro y _ (⟨_,e⟩|⟨no,_⟩)
      · exact (map_at mf e).symm
      · exact (no hi).elim
    · refine ⟨z,hz,.inr ⟨hi,rfl⟩,?_⟩
      rintro y _ (⟨k,_⟩|⟨_,e⟩)
      · exact (hi k).elim
      · exact e)
  refine ⟨F,same ▸ rc,mr,fun i iw ni => map_at mr ((rel.2 i z iw hz).mpr (.inr ⟨ni,rfl⟩)),?_⟩
  intro i y hi
  have hi' := V.omega_ord.1 n hn i hi
  exact ⟨fun e => (rel.2 i y hi' (pair_domain mf e).2).mpr (.inl ⟨hi,e⟩),
    fun e => ((rel.2 i y hi' (pair_domain mr e).2).mp e).elim And.right (fun h => (h.1 hi).elim)⟩


variable {A U i j n a c K O C E S W Q D F T β γ : V.obj} {J : V.obj → Prop}

theorem sharp_actual_em_inner_truncate
    (uc : sharpLiteralConstructible V A U) (au : V.mem A U)
    (nw : V.mem n V.omega) (am : V.Map a V.omega U) :
    ∃ r, sharpLiteralConstructible V A r ∧ V.Map r V.omega U ∧
      (∀ i, V.mem i V.omega → ¬ V.mem i n → V.app r i = A) ∧
      sharpAssignmentAgree V n a r ∧ ∀ i, V.mem i n → V.app r i = V.app a i := by
  have Z := sharp_actual_em_inner_zf V A
  obtain ⟨f,fm,ag⟩ := sharp_assignment_prefix am nw
  have fc := sharp_actual_em_inner_finite_maps nw fm
    (fun _ ni => Z.transitive _ _ uc (fm.2 _ ni).1)
  obtain ⟨r,rc,rm,t,fr⟩ := sharp_actual_em_inner_constant_pad Z uc fc au nw fm
  have ar : sharpAssignmentAgree V n a r := fun i y hi => (ag i y hi).trans (fr i y hi)
  exact ⟨r,rc,rm,t,ar,fun i hi =>
    map_at rm ((ar _ _ hi).mp (am.2 _ (V.omega_ord.1 _ nw _ hi)).2)⟩

/-- Pairwise internal agreement plus the supplied ordinary tail gives
the actual original ground-good receiver, on the same points. -/
theorem sharp_actual_em_tail_ground (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) β) :
    groundGood V A J := by
  have ord := fun x h => (tail.ord x h).1
  refine ⟨ord,tail.blocks,tail.good,?_,fun _ hi => sharp_actual_em_inner_limits tail hi⟩
  intro i hi _ _
  obtain ⟨K,_,_,_,_,f⟩ := sharp_actual_em_cut_at A (ord _ hi)
  have lk := sharp_actual_em_order_last f.1.2
  refine ⟨K,lk,sharp_actual_em_receiver_elementary ord
    (sharp_actual_em_receiver_cofinal og tail.blocks) ?_ hi lk⟩
  intro k j U W hk hj kj lu lw
  obtain ⟨_,_,_,_,r,full⟩ := sharp_actual_em_cut_frame (ord _ hk) lu
  obtain ⟨_,_,_,_,s,_⟩ := sharp_actual_em_cut_frame (ord _ hj) lw
  have eq := sharp_actual_em_tail_internal og ag tail hk hj kj r s
  exact (sharp_actual_em_pairwise_elementary (sharp_actual_em_cut_sub r s kj) r.2 s.2
    (fun c a cc am => eq _ _ cc ((full _).mpr am))).2
end IU13B2.Dyadic.InternalTree.Loom

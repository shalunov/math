import IU13BNativePayoffScan
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.StemCode
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective

namespace IU13B1.Skipped
variable {V : ZFCModel.{0}} {Γ : Type} {ρ : Γ → Nat → V.obj}

/-- Original Stage with the Baire graph read through its registered
binary Address code. Numeric bounds are made explicit without changing
any comparison or clock/tape role. -/
def NativeBitStage (V : ZFCModel.{0}) (π e u v a b f n : V.obj) :=
  (∃ z, V.mem z V.omega ∧ Bit V π f n z ∧ ¬V.mem z n) ∧
  (∀ i, V.mem i V.omega → ∀ j, V.mem j V.omega →
   ∀ s, V.mem s V.omega → ∀ t, V.mem t V.omega →
    V.mem i n → V.mem j n → Bit V π f i s → Bit V π f j t →
    (V.mem i j ↔ V.mem s t)) ∧
  (∀ i, V.mem i V.omega → ∀ z, V.mem z V.omega → V.mem i n → V.mem z n →
    Bit V π f i z → V.mem z e ∧ (V.mem i a ↔ V.mem z u) ∧ (V.mem i b ↔ V.mem z v)) ∧
  ∀ z, V.mem z V.omega → V.mem z n → V.mem z e →
    ∃ i, V.mem i V.omega ∧ V.mem i n ∧ Bit V π f i z

theorem native_bit_stage_exact {π e u v a b code f n : V.obj}
    (hn : V.mem n V.omega) (fm : V.Map f V.omega V.omega)
    (fc : ∀ i j, V.mem i V.omega → V.mem j V.omega →
      (Bit V π code i j ↔ V.atPair f i j)) :
    NativeBitStage V π e u v a b code n ↔ Stage V e u v a b f n := by
  have sn := V.omega_ord.1 _ hn
  constructor
  · rintro ⟨⟨z,zw,h,lt⟩,q,r,s⟩
    refine ⟨⟨z,(fc _ _ hn zw).mp h,lt⟩,?_,?_,?_⟩
    · intro i j w t iw jw iw' jt
      obtain ⟨iω,wω⟩ := pair_domain fm iw'
      obtain ⟨jω,tω⟩ := pair_domain fm jt
      exact q _ iω _ jω _ wω _ tω iw jw ((fc _ _ iω wω).mpr iw') ((fc _ _ jω tω).mpr jt)
    · intro i z hi hz iz
      obtain ⟨iω,zω⟩ := pair_domain fm iz
      exact r _ iω _ zω hi hz ((fc _ _ iω zω).mpr iz)
    · intro z hz h
      obtain ⟨i,iw,hi,iz⟩ := s _ (sn _ hz) hz h
      exact ⟨i,hi,(fc _ _ iw (sn _ hz)).mp iz⟩
  · rintro ⟨⟨z,g,lt⟩,q,r,s⟩
    refine ⟨⟨z,(pair_domain fm g).2,(fc _ _ hn (pair_domain fm g).2).mpr g,lt⟩,?_,?_,?_⟩
    · intro i iw j jw w ww t tw hi hj a b
      exact q _ _ _ _ hi hj ((fc _ _ iw ww).mp a) ((fc _ _ jw tw).mp b)
    · intro i iw z zw hi hz p
      exact r _ _ hi hz ((fc _ _ iw zw).mp p)
    · intro z zw hz h
      obtain ⟨i,hi,iz⟩ := s _ hz h
      exact ⟨i,(sn _ hi),hi,(fc _ _ (sn _ hi) zw).mpr iz⟩

theorem native_bit_stage_scan (π : V.obj) {e u v a b f : V.obj → V.obj}
    (re : Register V e) (ru : Register V u) (rv : Register V v)
    (ra : Register V a) (rb : Register V b) (rf : Register V f)
    {n : Γ → V.obj} (ln : Label (V := V) ρ n) :
    ScanTest V ρ (fun g r => NativeBitStage V π (e r) (u r) (v r) (a r) (b r) (f r) (n g)) := by
  unfold NativeBitStage
  apply ScanTest.both
  · apply ScanTest.some
    exact (rf.bit π ln.prev (Label.top _)).both ((ScanTest.atom (Label.top _) ln.prev).neg)
  apply ScanTest.both
  · apply ScanTest.all
    apply ScanTest.all
    apply ScanTest.all
    apply ScanTest.all
    apply ScanTest.imp (ScanTest.atom (Label.top _).prev.prev.prev ln.prev.prev.prev.prev)
    apply ScanTest.imp (ScanTest.atom (Label.top _).prev.prev ln.prev.prev.prev.prev)
    apply ScanTest.imp (rf.bit π (Label.top _).prev.prev.prev (Label.top _).prev)
    apply ScanTest.imp (rf.bit π (Label.top _).prev.prev (Label.top _))
    exact (ScanTest.atom (Label.top _).prev.prev.prev (Label.top _).prev.prev).equiv
      (ScanTest.atom (Label.top _).prev (Label.top _))
  apply ScanTest.both
  · apply ScanTest.all
    apply ScanTest.all
    apply ScanTest.imp (ScanTest.atom (Label.top _).prev ln.prev.prev)
    apply ScanTest.imp (ScanTest.atom (Label.top _) ln.prev.prev)
    apply ScanTest.imp (rf.bit π (Label.top _).prev (Label.top _))
    exact (re.2 (Label.top _)).both (((ra.2 (Label.top _).prev).equiv (ru.2 (Label.top _))).both
      ((rb.2 (Label.top _).prev).equiv (rv.2 (Label.top _))))
  apply ScanTest.all
  apply ScanTest.imp (ScanTest.atom (Label.top _) ln.prev)
  apply ScanTest.imp (re.2 (Label.top _))
  apply ScanTest.some
  exact (ScanTest.atom (Label.top _) ln.prev.prev).both (rf.bit π (Label.top _) (Label.top _).prev)

end IU13B1.Skipped

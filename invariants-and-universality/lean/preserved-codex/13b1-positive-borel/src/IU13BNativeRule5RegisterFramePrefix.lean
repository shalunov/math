import IU13BNativeRule5RegisterFrameFormula
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}} {P Raw k U S F Nm Var Global : V.obj}
  {T T' D D' : V.obj → Prop}

theorem emit_not (R : Rows V P Raw k U S F Nm Var Global)
    (a : Emits V Raw k U S F Nm T D) :
    Emits V Raw k U S F Nm (fun g => ¬ T g) D :=
  (emit_imp R a (emit_bot R)).change (fun _ _ => Iff.rfl)
    (fun _ _ h => h.elim id False.elim)

theorem emit_and (R : Rows V P Raw k U S F Nm Var Global)
    (a : Emits V Raw k U S F Nm T D) (b : Emits V Raw k U S F Nm T' D') :
    Emits V Raw k U S F Nm (fun g => T g ∧ T' g) (fun j => D j ∨ D' j) :=
  (emit_not R (emit_imp R a (emit_not R b))).change (fun _ _ =>
    ⟨fun h => ⟨Classical.byContradiction (fun n => h (fun x _ => n x)),
        Classical.byContradiction (fun n => h (fun _ y => n y))⟩,
      fun h k => k h.1 h.2⟩) (fun _ _ h => h)

variable {θ W β : V.obj}

theorem emit_slot (o : V.Ordinal θ) (w : levels V θ W)
    (bt : V.mem (V.succ β) (V.succ θ))
    (R : Rows V P Raw k (V.app W (V.succ β)) S F Nm Var Global)
    (vars : Variables V Var Nm Global) {i : V.obj} (iw : V.mem i V.omega) :
    Emits V Raw k (V.app W (V.succ β)) S F Nm
      (fun g => V.mem (V.app g i) (V.app W β)) (fun j => j = i) := by
  let U := V.app W (V.succ β)
  have atom := emit_atom R (variable_operand vars (V.laws.infinity.1.2 _ iw))
    (variable_operand vars V.laws.infinity.1.1) false
  have deny := universal R (A := fun j => j = i) (emit_not R atom)
    (fun g x => ¬ V.mem (V.app g i) x) (by
      intro g gm x xu f fm sh
      change (¬ V.mem (V.app f (V.succ i)) (V.app f V.empty)) ↔ _
      rw [map_at fm (sh.2 _ iw),map_at fm sh.1]) (by
        intro j jw h
        exact h.elim (V.succ_inj jw iw) (fun e => (V.succ_ne j e).elim))
  apply (emit_not R deny).change _ (fun _ _ h => h)
  intro g gm
  refine Iff.trans ?_ (native_inside_value_iff o w bt)
  exact ⟨fun h => Classical.byContradiction (fun n => h (fun y yu m => n ⟨y,yu,m⟩)),
    fun ⟨y,yu,m⟩ h => h y yu m⟩

def InLow (V : ZFCModel.{0}) (Low q g : V.obj) :=
  ∀ i x, V.mem i q → V.atPair g i x → V.mem x Low

private def ProgramAt (V : ZFCModel.{0}) (Ω z Raw k e n : V.obj) :=
  V.mem n Ω ∧ V.mem (raw V e k z) Raw ∧ ∀ t i j, edge V e t i j → V.mem i n

/-- For internal induction, all occurrences of omega and zero are bound
as parameters. Access to the assignment uses its graph. -/
private def PrefixAt (V : ZFCModel.{0}) (Ω z Raw k U S F Nm Low q : V.obj) :=
  ∀ e n, ProgramAt V Ω z Raw k e n → ∃ a m i, ProgramAt V Ω z Raw k a m ∧
    V.sub n m ∧ Extends V e n a ∧ V.mem i m ∧
    ∀ E l, ProgramAt V Ω z Raw k E l → Extends V a m E →
      (∀ g, V.Map g Ω U → (V.atPair S (packet V E k i Nm) g ↔ InLow V Low q g)) ∧
      ∀ j, V.mem j Ω → V.atPair F (raw V E k i) j → V.mem j q

private theorem dRaw (a b c d : Nat) :
    V.D (fun s => V.mem (raw V (s a) (s b) (s c)) (s d)) := by
  have h : V.D (fun s => ∃ x, x = V.ordered (s a) (s b) ∧ V.atPair (s d) x (s c)) :=
    by sets16410
  exact h.congr fun _ => ⟨by rintro ⟨_,rfl,t⟩; exact t,fun t => ⟨_,rfl,t⟩⟩

private theorem dFree (a b c d j : Nat) :
    V.D (fun s => V.atPair (s d) (raw V (s a) (s b) (s c)) (s j)) := by
  have h : V.D (fun s => ∃ x y, x = V.ordered (s a) (s b) ∧ y = V.ordered x (s c) ∧
    V.atPair (s d) y (s j)) := by sets16410
  exact h.congr fun _ => ⟨by rintro ⟨_,_,rfl,rfl,t⟩; exact t,fun t => ⟨_,_,rfl,rfl,t⟩⟩

private theorem dPacket (a b c d j m : Nat) :
    V.D (fun s => V.atPair (s d) (packet V (s a) (s b) (s c) (s m)) (s j)) := by
  have h : V.D (fun s => ∃ x y z, x = V.ordered (s a) (s b) ∧ y = V.ordered x (s c) ∧
    z = V.ordered y (s m) ∧ V.atPair (s d) z (s j)) := by sets16410
  exact h.congr fun _ => ⟨by rintro ⟨_,_,_,rfl,rfl,rfl,t⟩; exact t,
    fun t => ⟨_,_,_,rfl,rfl,rfl,t⟩⟩

private theorem dPrefix :
    V.D (fun s => PrefixAt V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 0)) := by
  unfold PrefixAt ProgramAt Extends edge InLow
  repeat first | apply dRaw | apply dPacket | apply dFree | apply D.atom | apply D.atPair | apply D.graph | apply D.sub | apply D.both | apply D.iff | apply D.imp | apply D.some | apply D.every

/-- One actual formula for all retained coordinates, including a
nonstandard finite number of them. No omega-standardness assumption. -/
theorem emit_prefix (o : V.Ordinal θ) (w : levels V θ W)
    (bt : V.mem (V.succ β) (V.succ θ))
    (R : Rows V P Raw k (V.app W (V.succ β)) S F Nm Var Global)
    (vars : Variables V Var Nm Global) {q : V.obj} (qw : V.mem q V.omega) :
    Emits V Raw k (V.app W (V.succ β)) S F Nm
      (InLow V (V.app W β) q) (fun j => V.mem j q) := by
  let U := V.app W (V.succ β)
  let L := V.app W β
  let args := push V.omega (push V.empty (push Raw (push k (push U
    (push S (push F (push Nm (V.env L))))))))
  refine V.induct args _ dPrefix ?_ ?_ q qw
  · change Emits V Raw k U S F Nm (InLow V L V.empty) (fun j => V.mem j V.empty)
    exact (emit_not R (emit_bot R)).change (fun _ _ =>
      ⟨fun _ _ _ h => (V.laws.empty_spec _ h).elim,fun _ h => h⟩) (fun _ _ h => h.elim)
  intro i iw h
  change Emits V Raw k U S F Nm (InLow V L i) (fun j => V.mem j i) at h
  change Emits V Raw k U S F Nm (InLow V L (V.succ i)) (fun j => V.mem j (V.succ i))
  apply (emit_and R h (emit_slot o w bt R vars iw)).change _ (fun _ _ h => (V.mem_succ _ _).mpr h)
  intro g gm
  constructor
  · rintro ⟨prior,now⟩ j x jh gx
    rcases (V.mem_succ _ _).mp jh with ji|rfl
    · exact prior _ _ ji gx
    exact (map_at gm gx) ▸ now
  exact fun a => ⟨fun j x jh gx => a _ _ (succ_sub _ _ _ jh) gx,
    a _ _ (succ_here V i) (gm.2 i iw).2⟩

theorem emit_constant_inside (o : V.Ordinal θ) (w : levels V θ W)
    (bt : V.mem (V.succ β) (V.succ θ))
    (R : Rows V P Raw k (V.app W (V.succ β)) S F Nm Var Global)
    (vars : Variables V Var Nm Global) {x : V.obj} (c : Constant V Var Nm Global x) :
    Emits V Raw k (V.app W (V.succ β)) S F Nm
      (fun _ => V.mem x (V.app W β)) (fun _ => False) := by
  have atom := emit_atom R (constant_operand c) (variable_operand vars V.laws.infinity.1.1) false
  have deny := universal R (A := fun _ => False) (emit_not R atom)
    (fun _ y => ¬ V.mem x y) (by
      intro g gm y yu f fm sh
      change (¬ V.mem x (V.app f V.empty)) ↔ _
      rw [map_at fm sh.1]) (fun j _ h => h.elim id (V.succ_ne j))
  apply (emit_not R deny).change _ (fun _ _ h => h)
  intro g gm
  refine Iff.trans ?_ (native_inside_value_iff o w bt)
  exact ⟨fun h => Classical.byContradiction (fun n => h (fun y yu m => n ⟨y,yu,m⟩)),
    fun ⟨y,yu,m⟩ h => h y yu m⟩

theorem emit_inside (o : V.Ordinal θ) (w : levels V θ W)
    (bt : V.mem (V.succ β) (V.succ θ))
    (R : Rows V P Raw k (V.app W (V.succ β)) S F Nm Var Global)
    (vars : Variables V Var Nm Global) {q δ τ : V.obj} (qw : V.mem q V.omega)
    (d : Constant V Var Nm Global δ) (t : Constant V Var Nm Global τ) :
    Emits V Raw k (V.app W (V.succ β)) S F Nm
      (fun g => V.mem δ (V.app W β) ∧ V.mem τ (V.app W β) ∧
        ∀ i, V.mem i q → V.mem (V.app g i) (V.app W β)) (fun j => V.mem j q) := by
  have p := emit_and R (emit_constant_inside o w bt R vars d)
    (emit_and R (emit_constant_inside o w bt R vars t) (emit_prefix o w bt R vars qw))
  apply p.change _ (fun _ _ h => h.elim False.elim (fun x => x.elim False.elim id))
  intro g gm
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact ⟨fun h i iq => h _ _ iq (gm.2 _ (V.omega_ord.1 _ qw _ iq)).2,
    fun h i _ iq v => (map_at gm v) ▸ h i iq⟩

end IU13B1.RankClock.Rule5.Frame

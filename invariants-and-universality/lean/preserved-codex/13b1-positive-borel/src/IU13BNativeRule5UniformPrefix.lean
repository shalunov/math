import IU13BNativeRule5UniformFormula
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5.Frame.Uniform
open Scope
variable {V : ZFCModel.{0}} {P Raw k X F Nm Var Global : V.obj}
def Below (V : ZFCModel.{0}) (U x : V.obj) := ∃ y, V.mem y U ∧ V.mem x y

theorem many_slot (R : Family V P Raw k X F Nm Var Global)
    (vars : Variables V Var Nm Global) {i : V.obj} (iw : V.mem i V.omega) :
    Uniformly V Raw k X F Nm
      (fun U g => Below V U (V.app g i)) (fun j => j = i) := by
  have atom := many_atom R (uVariable vars (V.laws.infinity.1.2 _ iw))
    (uVariable vars V.laws.infinity.1.1) false
  have deny := forAll R (A := fun j => j = i) (many_not R atom)
    (fun _ g x => ¬ V.mem (V.app g i) x) (by
      intro U S us g gm x xu f fm sh
      change (¬ V.mem (V.app f (V.succ i)) (V.app f V.empty)) ↔ _
      rw [map_at fm (sh.2 _ iw),map_at fm sh.1]) (by
        intro j jw h
        exact h.elim (V.succ_inj jw iw) (fun e => (V.succ_ne j e).elim))
  apply (many_not R deny).change _ (fun _ _ h => h)
  intro U S us g gm
  exact ⟨fun h => Classical.byContradiction (fun n => h (fun y yu m => n ⟨y,yu,m⟩)),
    fun ⟨y,yu,m⟩ h => h y yu m⟩

def InPrefix (V : ZFCModel.{0}) (Low q g : V.obj) :=
  ∀ i x, V.mem i q → V.atPair g i x → Below V Low x

private def ProgramAt (V : ZFCModel.{0}) (Ω z Raw k e n : V.obj) :=
  V.mem n Ω ∧ V.mem (raw V e k z) Raw ∧ ∀ t i j, edge V e t i j → V.mem i n

/-- For internal induction, all occurrences of omega and zero are bound
as parameters. Access to the assignment uses its graph. -/
private def PrefixAt (V : ZFCModel.{0}) (Ω z Raw k X F Nm q : V.obj) :=
  ∀ e n, ProgramAt V Ω z Raw k e n → ∃ a m i, ProgramAt V Ω z Raw k a m ∧
    V.sub n m ∧ Extends V e n a ∧ V.mem i m ∧
    ∀ E l, ProgramAt V Ω z Raw k E l → Extends V a m E → ∀ U S, V.atPair X U S →
      (∀ g, V.Map g Ω U → (V.atPair S (packet V E k i Nm) g ↔ InPrefix V U q g)) ∧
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
    V.D (fun s => PrefixAt V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0)) := by
  unfold PrefixAt ProgramAt Extends edge InPrefix Below
  repeat first | apply dRaw | apply dPacket | apply dFree | apply D.atom | apply D.atPair | apply D.graph | apply D.sub | apply D.both | apply D.iff | apply D.imp | apply D.some | apply D.every

/-- One actual formula for all retained coordinates, including a
nonstandard finite number of them. No omega-standardness assumption. -/
theorem many_prefix (R : Family V P Raw k X F Nm Var Global)
    (vars : Variables V Var Nm Global) {q : V.obj} (qw : V.mem q V.omega) :
    Uniformly V Raw k X F Nm
      (fun U => InPrefix V U q) (fun j => V.mem j q) := by
  let args := push V.omega (push V.empty (push Raw (push k (push X (push F (V.env Nm))))))
  refine V.induct args _ dPrefix ?_ ?_ q qw
  · change Uniformly V Raw k X F Nm (fun U => InPrefix V U V.empty) (fun j => V.mem j V.empty)
    exact (many_not R (many_bot R)).change (fun _ _ _ _ _ =>
      ⟨fun _ _ _ h => (V.laws.empty_spec _ h).elim,fun _ h => h⟩) (fun _ _ h => h.elim)
  intro i iw h
  change Uniformly V Raw k X F Nm (fun U => InPrefix V U i) (fun j => V.mem j i) at h
  change Uniformly V Raw k X F Nm (fun U => InPrefix V U (V.succ i)) (fun j => V.mem j (V.succ i))
  apply (many_and R h (many_slot R vars iw)).change _ (fun _ _ h => (V.mem_succ _ _).mpr h)
  intro U S us g gm
  constructor
  · rintro ⟨prior,now⟩ j x jh gx
    rcases (V.mem_succ _ _).mp jh with ji|rfl
    · exact prior _ _ ji gx
    exact (map_at gm gx) ▸ now
  exact fun a => ⟨fun j x jh gx => a _ _ (succ_sub _ _ _ jh) gx,
    a _ _ (succ_here V i) (gm.2 i iw).2⟩

theorem many_constant_inside (R : Family V P Raw k X F Nm Var Global)
    (vars : Variables V Var Nm Global) {x : V.obj} (c : Constant V Var Nm Global x) :
    Uniformly V Raw k X F Nm
      (fun U _ => Below V U x) (fun _ => False) := by
  have atom := many_atom R (uConstant c) (uVariable vars V.laws.infinity.1.1) false
  have deny := forAll R (A := fun _ => False) (many_not R atom)
    (fun _ _ y => ¬ V.mem x y) (by
      intro U S us g gm y yu f fm sh
      change (¬ V.mem x (V.app f V.empty)) ↔ _
      rw [map_at fm sh.1]) (fun j _ h => h.elim id (V.succ_ne j))
  apply (many_not R deny).change _ (fun _ _ h => h)
  intro U S us g gm
  exact ⟨fun h => Classical.byContradiction (fun n => h (fun y yu m => n ⟨y,yu,m⟩)),
    fun ⟨y,yu,m⟩ h => h y yu m⟩

theorem many_inside (R : Family V P Raw k X F Nm Var Global)
    (vars : Variables V Var Nm Global) {q δ τ : V.obj} (qw : V.mem q V.omega)
    (d : Constant V Var Nm Global δ) (t : Constant V Var Nm Global τ) :
    Uniformly V Raw k X F Nm
      (fun U g => Below V U δ ∧ Below V U τ ∧
        ∀ i, V.mem i q → Below V U (V.app g i)) (fun j => V.mem j q) := by
  have p := many_and R (many_constant_inside R vars d)
    (many_and R (many_constant_inside R vars t) (many_prefix R vars qw))
  apply p.change _ (fun _ _ h => h.elim False.elim (fun x => x.elim False.elim id))
  intro U S us g gm
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact ⟨fun h i iq => h _ _ iq (gm.2 _ (V.omega_ord.1 _ qw _ iq)).2,
    fun h i _ iq v => (map_at gm v) ▸ h i iq⟩


end IU13B1.RankClock.Rule5.Frame.Uniform

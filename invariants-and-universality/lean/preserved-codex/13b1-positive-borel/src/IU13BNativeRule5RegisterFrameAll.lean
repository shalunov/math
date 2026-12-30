import IU13BNativeRule5RegisterFramePrefix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}} {P Raw k U S F Nm Var Global : V.obj}

namespace InternalAll
private def ProgramAt (V : ZFCModel.{0}) (Ω z Raw k e n : V.obj) :=
  V.mem n Ω ∧ V.mem (raw V e k z) Raw ∧ ∀ t i j, edge V e t i j → V.mem i n

/-- For internal induction, all occurrences of omega and zero are bound
as parameters. Access to the assignment uses its graph. -/
private def SeriesAt (V : ZFCModel.{0}) (Ω z Raw k U S F Nm Z q u : V.obj) :=
  ∀ e n, ProgramAt V Ω z Raw k e n → ∃ a m i, ProgramAt V Ω z Raw k a m ∧
    V.sub n m ∧ Extends V e n a ∧ V.mem i m ∧
    ∀ E l, ProgramAt V Ω z Raw k E l → Extends V a m E →
      (∀ g, V.Map g Ω U → (V.atPair S (packet V E k i Nm) g ↔ ∀ b, V.mem b q → V.atPair Z b g)) ∧
      ∀ j, V.mem j Ω → V.atPair F (raw V E k i) j → V.mem j u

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

private theorem dSeries :
    V.D (fun s => V.sub (s 0) (s 10) → ∃ u, u = V.succ (s 0) ∧
      SeriesAt V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 0) u) := by
  unfold SeriesAt ProgramAt Extends edge
  repeat first | apply dRaw | apply dPacket | apply dFree | apply D.atom | apply D.atPair | apply D.succEq | apply D.graph | apply D.sub | apply D.both | apply D.iff | apply D.imp | apply D.some | apply D.every

end InternalAll
open InternalAll

/-- Internal finite conjunction with a reserved stack identifier at
slot zero. The i-th conjunct can also read the actual tuple through
slot i+1. The relation Z is the internal truth graph for these clauses. -/
theorem emit_all_slots (R : Rows V P Raw k U S F Nm Var Global)
    {Z q : V.obj} (qw : V.mem q V.omega)
    (slot : ∀ i, V.mem i q → Emits V Raw k U S F Nm
      (fun g => V.atPair Z i g) (fun j => V.mem j (V.succ (V.succ i)))) :
    Emits V Raw k U S F Nm (fun g => ∀ i, V.mem i q → V.atPair Z i g)
      (fun j => V.mem j (V.succ q)) := by
  let args := push V.omega (push V.empty (push Raw (push k (push U
    (push S (push F (push Nm (push Z (V.env q)))))))))
  have all : ∀ n, V.mem n V.omega → V.sub n q → ∃ u, u = V.succ n ∧
      SeriesAt V V.omega V.empty Raw k U S F Nm Z n u := by
    refine V.induct args _ dSeries ?_ ?_
    · intro _
      refine ⟨_,rfl,?_⟩
      change Emits V Raw k U S F Nm (fun g => ∀ i, V.mem i V.empty → V.atPair Z i g)
        (fun j => V.mem j (V.succ V.empty))
      exact (emit_not R (emit_bot R)).change (fun _ _ =>
        ⟨fun _ _ h => (V.laws.empty_spec _ h).elim,fun _ h => h⟩) (fun _ _ h => h.elim)
    intro i iw ih sub
    change V.sub (V.succ i) q at sub
    obtain ⟨u,rfl,h⟩ := ih (fun _ v => sub _ (succ_sub V _ _ v))
    change Emits V Raw k U S F Nm (fun g => ∀ b, V.mem b i → V.atPair Z b g)
      (fun j => V.mem j (V.succ i)) at h
    refine ⟨_,rfl,?_⟩
    change Emits V Raw k U S F Nm (fun g => ∀ b, V.mem b (V.succ i) → V.atPair Z b g)
      (fun j => V.mem j (V.succ (V.succ i)))
    have node := slot i (sub _ (succ_here V i))
    apply (emit_and R h node).change _ (fun j _ a => a.elim (succ_sub V _ j) id)
    intro g gm
    constructor
    · rintro ⟨old,new⟩ b hb
      rcases (V.mem_succ _ _).mp hb with bi|rfl
      · exact old _ bi
      exact new
    exact fun a => ⟨fun b hb => a b (succ_sub V _ _ hb),a _ (succ_here V i)⟩
  obtain ⟨_,rfl,h⟩ := all _ qw (fun _ v => v)
  exact h

end IU13B1.RankClock.Rule5.Frame

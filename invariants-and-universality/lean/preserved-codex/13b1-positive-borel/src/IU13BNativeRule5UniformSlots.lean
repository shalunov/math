import IU13BNativeRule5UniformPrefix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5.Frame.Uniform
open Scope
variable {V : ZFCModel.{0}} {P Raw k X F Nm Var Global : V.obj}

variable {Stamp q : V.obj}

/-- One retained slot, expressed using only graph entries. -/
def Keep (V : ZFCModel.{0}) (U Stamp Zero One i g : V.obj) :=
  ∃ t j x, V.atPair g Zero t ∧ j = V.succ i ∧ V.atPair g j x ∧ Retained V U Stamp Zero One t i x

theorem keep_read {U i g : V.obj} (iw : V.mem i V.omega) (gm : V.Map g V.omega U) :
    Keep V U Stamp V.empty V.one i g ↔
      Retained V U Stamp V.empty V.one (V.app g V.empty) i (V.app g (V.succ i)) := by
  constructor
  · rintro ⟨t,_,x,gt,rfl,gx,h⟩
    rw [map_at gm gt,map_at gm gx]
    exact h
  · exact fun h => ⟨_,_,_,(gm.2 _ V.laws.infinity.1.1).2,rfl,
      (gm.2 _ (V.laws.infinity.1.2 _ iw)).2,h⟩

namespace AllWorlds
private def ProgramAt (V : ZFCModel.{0}) (Ω z Raw k e n : V.obj) :=
  V.mem n Ω ∧ V.mem (raw V e k z) Raw ∧ ∀ t i j, edge V e t i j → V.mem i n

/-- For internal induction, all occurrences of omega and zero are bound
as parameters. Access to the assignment uses its graph. -/
private def SeriesAt (V : ZFCModel.{0}) (Ω z Raw k X One F Nm Stamp q u : V.obj) :=
  ∀ e n, ProgramAt V Ω z Raw k e n → ∃ a m i, ProgramAt V Ω z Raw k a m ∧
    V.sub n m ∧ Extends V e n a ∧ V.mem i m ∧
    ∀ E l, ProgramAt V Ω z Raw k E l → Extends V a m E → ∀ U S, V.atPair X U S →
      (∀ g, V.Map g Ω U → (V.atPair S (packet V E k i Nm) g ↔ ∀ b, V.mem b q → Keep V U Stamp z One b g)) ∧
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
  unfold SeriesAt ProgramAt Extends edge Keep Retained ScopedTaggedRead ScopedTaggedSlot
  repeat first | apply dRaw | apply dPacket | apply dFree | apply D.succEq | apply D.either | apply D.neg | apply D.orderedEq | apply D.atom | apply D.atPair | apply D.graph | apply D.sub | apply D.both | apply D.iff | apply D.imp | apply D.some | apply D.every

end AllWorlds
open AllWorlds

/-- Internal finite conjunction with a reserved stack identifier at
slot zero. The i-th conjunct can also read the actual tuple through
slot i+1. All evaluators use the identical row indices and code. -/
theorem many_all_slots (R : Family V P Raw k X F Nm Var Global)
    (qw : V.mem q V.omega)
    (slot : ∀ i, V.mem i q → Uniformly V Raw k X F Nm
      (fun U g => Keep V U Stamp V.empty V.one i g) (fun j => V.mem j (V.succ (V.succ i)))) :
    Uniformly V Raw k X F Nm (fun U g => ∀ i, V.mem i q → Keep V U Stamp V.empty V.one i g)
      (fun j => V.mem j (V.succ q)) := by
  let args := push V.omega (push V.empty (push Raw (push k (push X
    (push V.one (push F (push Nm (push Stamp (V.env q)))))))))
  have all : ∀ n, V.mem n V.omega → V.sub n q → ∃ u, u = V.succ n ∧
      SeriesAt V V.omega V.empty Raw k X V.one F Nm Stamp n u := by
    refine V.induct args _ dSeries ?_ ?_
    · intro _
      refine ⟨_,rfl,?_⟩
      change Uniformly V Raw k X F Nm (fun U g => ∀ i, V.mem i V.empty → Keep V U Stamp V.empty V.one i g)
        (fun j => V.mem j (V.succ V.empty))
      exact (many_not R (many_bot R)).change (fun _ _ _ _ _ =>
        ⟨fun _ _ h => (V.laws.empty_spec _ h).elim,fun _ h => h⟩) (fun _ _ h => h.elim)
    intro i iw ih sub
    change V.sub (V.succ i) q at sub
    obtain ⟨u,rfl,h⟩ := ih (fun _ v => sub _ (succ_sub V _ _ v))
    change Uniformly V Raw k X F Nm (fun U g => ∀ b, V.mem b i → Keep V U Stamp V.empty V.one b g)
      (fun j => V.mem j (V.succ i)) at h
    refine ⟨_,rfl,?_⟩
    change Uniformly V Raw k X F Nm (fun U g => ∀ b, V.mem b (V.succ i) → Keep V U Stamp V.empty V.one b g)
      (fun j => V.mem j (V.succ (V.succ i)))
    have node := slot i (sub _ (succ_here V i))
    apply (many_and R h node).change _ (fun j _ a => a.elim (succ_sub V _ j) id)
    intro U S us g gm
    constructor
    · rintro ⟨old,new⟩ b hb
      rcases (V.mem_succ _ _).mp hb with bi|rfl
      · exact old _ bi
      exact new
    exact fun a => ⟨fun b hb => a b (succ_sub V _ _ hb),a _ (succ_here V i)⟩
  obtain ⟨_,rfl,h⟩ := all _ qw (fun _ v => v)
  exact h


/-- Each dictionary entry is available at every upper evaluator. -/
def Available (V : ZFCModel.{0}) (X Var Nm Global x : V.obj) :=
  (∀ U S, V.atPair X U S → V.mem x U) ∧ Constant V Var Nm Global x

theorem many_retained
    (R : Family V P Raw k X F Nm Var Global) (vars : Variables V Var Nm Global)
    (tr : ∀ U S, V.atPair X U S → V.isTrans U)
    (st : Available V X Var Nm Global Stamp)
    (ze : Available V X Var Nm Global V.empty) (on : Available V X Var Nm Global V.one)
    {i : V.obj} (iw : V.mem i V.omega) (ii : Available V X Var Nm Global i) :
    Uniformly V Raw k X F Nm
      (fun U g => Retained V U Stamp V.empty V.one (V.app g V.empty) i (V.app g (V.succ i)))
      (fun j => V.mem j (V.succ (V.succ i))) := by
  let pos : Nat → Slot V := push (.name Stamp) (push (.name V.empty)
    (push (.name V.one) (push (.bound V.empty) (push (.name i) (fun _ => .bound (V.succ i))))))
  have iw' := V.laws.infinity.1.2 _ iw
  have dw := V.laws.infinity.1.2 _ iw'
  have good : ∀ n, (pos n).ok Var Nm Global (V.succ (V.succ i)) := by
    rintro (_|_|_|_|_|n)
    · exact st.2
    · exact ze.2
    · exact on.2
    · change V.mem V.empty (V.succ (V.succ i))
      rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 iw' with eq|lt|gt
      · exact (V.mem_succ _ _).mpr (.inr eq)
      · exact below_top lt
      · exact (V.laws.empty_spec _ gt).elim
    · exact ii.2
    · exact at_top V (V.succ i)
  obtain ⟨φ,read⟩ := Retained_code 0 1 2 3 4 5
  apply (many_formula R vars φ dw pos good).change _ (fun _ _ h => h)
  intro U S us g gm
  exact read V U (tr _ _ us) (fun n => (pos n).read g) (by
    rintro (_|_|_|_|_|n)
    · exact st.1 _ _ us
    · exact ze.1 _ _ us
    · exact on.1 _ _ us
    · exact (gm.2 _ V.laws.infinity.1.1).1
    · exact ii.1 _ _ us
    · exact (gm.2 _ iw').1)

theorem many_retained_prefix
    (R : Family V P Raw k X F Nm Var Global) (vars : Variables V Var Nm Global)
    (tr : ∀ U S, V.atPair X U S → V.isTrans U)
    (st : Available V X Var Nm Global Stamp)
    (ze : Available V X Var Nm Global V.empty) (on : Available V X Var Nm Global V.one)
    (qw : V.mem q V.omega) (indices : ∀ i, V.mem i q → Available V X Var Nm Global i) :
    Uniformly V Raw k X F Nm
      (fun U g => ∀ i, V.mem i q →
        Retained V U Stamp V.empty V.one (V.app g V.empty) i (V.app g (V.succ i)))
      (fun j => V.mem j (V.succ q)) := by

  have all := many_all_slots R qw (fun i iq =>
    (many_retained R vars tr st ze on (V.omega_ord.1 _ qw _ iq) (indices _ iq)).change
      (fun _ _ _ _ gm => (keep_read (V.omega_ord.1 _ qw _ iq) gm).symm) (fun _ _ h => h))
  exact all.change (fun _ _ _ _ gm =>
    forall_congr' fun i => imp_congr_right (fun iq => keep_read (V.omega_ord.1 _ qw _ iq) gm))
    (fun _ _ h => h)

end IU13B1.RankClock.Rule5.Frame.Uniform

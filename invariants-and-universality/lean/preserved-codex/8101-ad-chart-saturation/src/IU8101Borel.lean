import IU8101Reconstruct
import D8111Sigma

/-! Closure of definable events on the literal internal charts.
For quantifiers we form the actual model sequence of sections. -/
open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {C : Chart M} {P Q : M.obj → Prop}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800

def reals (M : Model.{u}) : Chart M where
  X := Real M
  addr := Real.v
  box := M.power M.omega
  bound := fun r => (M.power_spec _ _).mpr r.sub
  near := IU821FO.Agree

def cut (C : Chart M) (P : M.obj → Prop) := Chart.part M C.box P

theorem cut_sub (C : Chart M) (d : D (base M) P) : M.sub (cut C P) C.box :=
  fun z h => ((Chart.part_spec (B:=C.box) d z).mp h).1

theorem cut_iff (C : Chart M) (d : D (base M) P) (x : C.X) :
    C.test (cut C P) x ↔ P (C.addr x) :=
  (Chart.part_spec d _).trans (and_iff_right (C.bound x))

def Test (C : Chart M) (P : M.obj → Prop) :=
  D (base M) P ∧ ∀ S, C.Sigma S → C.Has S (cut C P)

theorem Test.borel (p : Test C P) : C.Borel (fun x => P (C.addr x)) :=
  fun S σ => ⟨_,p.2 S σ,cut_iff C p.1⟩

theorem test_of_borel (d : D (base M) P) (h : C.Borel (fun x => P (C.addr x))) :
    Test C P := by
  refine ⟨d,fun S σ => ⟨cut_sub _ d,?_⟩⟩
  obtain ⟨E,e,a⟩ := h S σ
  apply σ.inter _ _ e e _ (cut_sub _ d)
  intro x
  rw [cut_iff _ d,a,and_self]

theorem test_open (d : D (base M) P) (o : C.IsOpen (fun x => P (C.addr x))) :
    Test C P := by
  refine ⟨d,fun _ σ => ⟨cut_sub _ d,σ.opens _ (cut_sub _ d) ?_⟩⟩
  have e : C.test (cut C P) = (fun x => P (C.addr x)) :=
    funext fun x => propext (cut_iff C d x)
  rwa [e]

theorem test_const (C : Chart M) (p : Prop) : Test C (fun _ => p) := by
  apply test_open _ (fun _ h => ⟨0,fun _ _ => h⟩)
  by_cases h : p
  · exact (D.no _).neg.congr fun _ => iff_of_true (fun a => a) h
  exact (D.no _).congr fun _ => iff_of_false (fun a => a) h

theorem Test.neg (p : Test C P) : Test C (fun z => ¬ P z) :=
  ⟨p.1.neg,fun S σ => ⟨cut_sub _ p.1.neg,σ.negate _ (p.2 S σ) _ (cut_sub _ p.1.neg)
    fun x => (cut_iff C p.1.neg x).trans (not_congr (cut_iff C p.1 x).symm)⟩⟩

theorem Test.and (p : Test C P) (q : Test C Q) : Test C (fun z => P z ∧ Q z) :=
  ⟨p.1.and q.1,fun S σ => ⟨cut_sub _ (p.1.and q.1),
    σ.inter _ _ (p.2 S σ) (q.2 S σ) _ (cut_sub _ (p.1.and q.1)) fun x =>
    (cut_iff C (p.1.and q.1) x).trans (and_congr (cut_iff C p.1 x).symm (cut_iff C q.1 x).symm)⟩⟩

theorem Test.congr (p : Test C P) (e : ∀ z, P z ↔ Q z) : Test C Q :=
  (show P = Q from funext fun z => propext (e z)) ▸ p

theorem Test.imp (p : Test C P) (q : Test C Q) : Test C (fun z => P z → Q z) :=
  (p.and q.neg).neg.congr fun _ =>
    ⟨fun h a => not_not.mp fun b => h ⟨a,b⟩,fun h a => a.2 (h a.1)⟩

theorem Test.iff (p : Test C P) (q : Test C Q) : Test C (fun z => P z ↔ Q z) :=
  ((p.imp q).and (q.imp p)).congr fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem test_ex {R : N M → M.obj → Prop} (d : IU8111DC.FamilyD R)
    (p : ∀ n, Test C (R n)) : Test C (fun z => ∃ n, R n z) := by
  have e : D (base M) (fun z => ∃ n, R n z) := by
    apply D.exN
    exact d (Num.norm (V.last _)) (V.root M).up
  have w : V (base M) (fun z => cut C (R (asN M z))) := by
    unfold cut Chart.part
    apply V.pick (V.const _)
    apply D.all
    exact ((V.last _).mem (V.last _).up).iff (((V.last _).mem (V.const C.box)).and
      (d (Num.norm (V.root M)).up.up (V.last _)))
  obtain ⟨G,g⟩ := IU641.FO.seq_exists (x:=fun n => cut C (R n)) w
  refine ⟨e,fun _ σ => ⟨cut_sub _ e,σ.union G ?_ _ (cut_sub _ e) ?_⟩⟩
  · intro i
    rw [IU641.FO.seq_read g]
    exact (p i).2 _ σ
  · intro x
    refine (cut_iff C e x).trans (exists_congr fun i => ?_)
    rw [IU641.FO.seq_read g]
    exact (cut_iff C (p i).1 x).symm

theorem test_all {R : N M → M.obj → Prop} (d : IU8111DC.FamilyD R)
    (p : ∀ n, Test C (R n)) : Test C (fun z => ∀ n, R n z) :=
  (test_ex (R:=fun i z => ¬ R i z) (fun n v => (d n v).neg)
    (fun i => (p i).neg)).neg.congr fun _ =>
      ⟨fun a i => not_not.mp fun b => a ⟨i,b⟩,fun a ⟨i,b⟩ => b (a i)⟩

theorem real_bit (i : N M) : Test (reals M) (fun z => M.mem i.v z) := by
  apply test_open ((V.const _).mem (V.root M))
  intro x h
  refine ⟨S i,fun y e => ?_⟩
  exact IU821FO.bit_one.mp ((e i (next i)).symm.trans (IU821FO.bit_one.mpr h))

end IU8101.FO

import IU11121RowsWitness
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11122
def Restricted (V : ZFCModel.{0}) (S h f A B C n e ω : V.obj) :=
  ∃ l, V.mem l ω ∧ ∀ z x y v, V.mem z S → ¬ V.mem z e → V.atPair h z (V.ordered x y) →
    TrueAt V A B C x y v ω → ¬ V.mem n v → ∃ j, V.mem j l ∧ Witness V f A B C n j x y v

theorem one_level {η : V.obj} (pr : Probability V.toSets S c η)
    (meas : Meas V.toSets S c p d h) (sq : ProdSet V.toSets V.omega V.omega Q)
    (cube : ProdSet V.toSets V.omega Q U) (mf : V.Map f V.omega Q)
    (onto : V.Onto f V.omega Q) (ev : Evaluation V i b μ p d ρ A B C r)
    (pg : Program V i Q U A B C) (mn : V.mem n V.omega) (hm : 0 < M) :
    ∃ e, V.mem e c ∧ Small V η e M.val ∧ Restricted V S h f A B C n e V.omega := by
  obtain ⟨E,mE,detect⟩ := detectors sq mf onto ev pg.2.2.1 n
  obtain ⟨g,mg,rd⟩ := gather meas.1 mE (fun j mj => meas.2 _ (mE.2 j mj).1)
  obtain ⟨u,_,un⟩ := union_event pr.1 mg
  obtain ⟨w,pref,read⟩ := measurable_prefixes pr.1 mg
  obtain ⟨l,e,ml,me,diff,sm⟩ := small_remainder pr pref.1 pref.increasing (pref.union mg un) hm
  refine ⟨e,me,sm,l,ml,?_⟩
  intro z x y v mz no app tv bit
  have inP := (meas.1.2 z mz).1
  rw [map_at meas.1 app] at inP
  obtain ⟨hx,hy⟩ := (prod_mem ev.law.2.1.1).mp inP
  have det (j) (mj : V.mem j V.omega) :
      V.mem z (V.app g j) ↔ Witness V f A B C n j x y v := by
    rw [rd _ mj,map_at meas.1 app,and_iff_right mz]
    exact detect _ mj _ _ _ hx hy tv
  obtain ⟨j,mj,wit⟩ := (failure mf onto cube pg.1 pg.2.1 tv mn).mp bit
  have hit := (un z).mpr ⟨j,mj,(det j mj).mpr wit⟩
  have got : V.mem z (V.app w l) := by
    by_contra bad
    exact no ((diff z).mpr ⟨hit,bad⟩)
  obtain ⟨a,ma,zg⟩ := (read _ ml _).mp got
  exact ⟨a,ma,(det _ (V.omega_ord.1 _ ml _ ma)).mp zg⟩

def Ticket (V : ZFCModel.{0}) (S h f A B C η u m n e : V.obj) :=
  (V.mem n m ∧ e = V.empty) ∨ ∃ i k, V.mem i V.omega ∧ NatAdd V.toSets m i n ∧
    V.atPair u (V.succ n) k ∧ GuardedSmall V η e k ∧ Restricted V S h f A B C i e V.omega

theorem dTicket (V : ZFCModel.{0}) (S h f A B C η u m n e : Nat) :
    V.D (fun z => Ticket V (z S) (z h) (z f) (z A) (z B) (z C) (z η) (z u) (z m) (z n) (z e)) := by
  unfold Ticket Restricted TrueAt Witness Below Recursive.Seen
  repeat' first | apply dGuardedSmall | apply liftNatAdd | apply D.atom |
    apply D.atPair | apply D.neg | apply D.some | apply D.both | apply D.either | apply D.iff |
    apply D.every | apply D.imp | apply liftatPair | apply liftatom | apply lifteq |
    apply tIndex | apply tOmega | apply tEmpty | apply tOrdered | apply tSucc

end
end IU11121.Spectra.FreshRows

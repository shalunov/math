import RR.ModelTickets
import RR.ModelSlice
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open IU8114.Oracle
variable {X Y u v : Real M} {a n q : N M}

/-- A stage is an actual internal proof-table certificate for a tagged
cylinder on one level. All three slots of q are internal naturals. -/
def Emits (X : Real M) (a n q : N M) :=
  Finite.Verified X (lo q) ∧
  Finite.Row (lo q) a (cp n (lo (hi q))) (cp 1 (hi (hi q)))

def Trial (X : Real M) (a n q : N M) (u : Real M) :=
  Emits X a n q ∧ InCyl u (hi (hi q))

theorem trialD (b : RV A x) (p : Num A i) (l : Num A j) (t : Num A k) (r : RV A y) :
    D A (fun z => Trial (x z) (i z) (j z) (k z) (y z)) :=
  ((Finite.validD b t.lo).and
    (Finite.rowD t.lo p (l.cp t.hi.lo) ((Num.const 1).cp t.hi.hi))).and
    (inCylD r t.hi.hi)

theorem trial_iff (X : Real M) (a n q : N M) (u : Real M) :
    Trial X a n q u ↔ lo (output X (cp 0 a) n q) = 1 ∧
      InCyl u (hi (output X (cp 0 a) n q)) := by
  by_cases h : Emits X a n q
  · unfold Emits at h
    simp only [Trial,Emits,h,true_and,output,lo_cp,hi_cp,certReport,ite_true]
  unfold Emits at h
  simp only [Trial,Emits,h,false_and,output,lo_cp,hi_cp,certReport,ite_true,ite_false,lo_zero,Ne.symm nz]

theorem level_iff_trials (X : Real M) (a n : N M) (u : Real M) :
    LevelOpen X (cp 0 a) n u ↔ ∃ q, Trial X a n q u :=
  exists_congr fun q => (trial_iff X a n q u).symm

theorem levelD (b : RV A x) (p : Num A i) (l : Num A j) (r : RV A y) :
    D A (fun z => LevelOpen (x z) (cp 0 (i z)) (j z) (y z)) := by
  apply D.congr (p:=fun z => ∃ q, Trial (x z) (i z) (j z) q (y z))
  · apply D.exN
    exact trialD b.up p.up l.up (Num.norm (V.last A)) r.up
  exact fun _ => (level_iff_trials ..).symm

theorem trial_local (b : Agree X Y (lo (lo q))) (c : Agree u v (lo (hi (hi q)))) :
    Trial X a n q u → Trial Y a n q v :=
  fun h => ⟨⟨(Joint.verified_local b).mp h.1.1,h.1.2⟩,h.2.transfer c⟩

theorem trial_join_local (X u : Real M) (a n q : N M)
    (p : Trial X a n q u) :
    ∃ k, ∀ Y v, Agree X Y k → Agree u v k → Trial Y a n q v :=
  ⟨plus (lo (lo q)) (lo (hi (hi q))),fun _ _ b c =>
    trial_local (b.mono (leP _ _)) (c.mono (leQ _ _)) p⟩

theorem level_open (X : Real M) (a n : N M) : Overt (LevelOpen X (cp 0 a) n) := by
  intro u h
  obtain ⟨q,v⟩ := (level_iff_trials ..).mp h
  exact ⟨_,fun _ y => (level_iff_trials ..).mpr ⟨q,trial_local (fun _ _ => rfl) y v⟩⟩

theorem trial_true (X : Real M) (a n q : N M) (u : Real M) (h : Trial X a n q u) :
    Finite.Out X a (cp n (lo (hi q))) (cp 1 (hi (hi q))) := ⟨lo q,h.1⟩

end FirstJump.Internal.Shifted

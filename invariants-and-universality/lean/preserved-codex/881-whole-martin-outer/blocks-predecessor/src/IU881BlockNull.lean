import IU881BlockStops
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

theorem missed_null (ad : AD M) (e : M.mem X (ActualBorel M)) (j l : N M)
    (r : 0 < width M m) (q : QPos M) : zeroEvent M d.μ (missed d X j l m q) := by
  have g := missed_test d ad e j l m q
  refine ⟨g.borel,?_⟩
  by_cases s : cutHas (CutOne M) q
  · apply envelope_zero ad d.m.1 g.borel (rationalCut_mem q)
      (fun h => qLt_irrefl q ((rationalCut_has _ _).mp (h _ s)))
    intro U u
    have c : tapeSequence M (testLow d X j U q) := low_sequence d X j U q
    have t := low_tests d ad e j U q
    have b := nameHit_borel d c t
    have y := actualBorel_open u.1
    have a : M.sub (nameHit d (testLow d X j U q)) U := by
      intro w v
      obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp b).1 _ v)
      obtain ⟨i,h⟩ := (nameHit_mem d c t x).mp v
      exact h.1 _ ((inputCell_spec _ _).mpr ⟨(M.power_spec _ _).mpr x.sub,by rw [view_eq]; exact own x i⟩)
    refine subChain (probability_mono d.m.1 g.borel (borel_meet e b) ?_)
      (subChain (stopped_bound d ad e j U q) (cut_left_scale_mono (rationalCut_mem q)
        (d.m.1.1.2 _ b) (d.m.1.1.2 _ y) (probability_mono d.m.1 b y a)))
    intro w v
    obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp g.borel).1 _ v)
    obtain ⟨z,_,f⟩ := (tapeSet_real g.code x).mp v
    obtain ⟨i,h⟩ := u.1.2 x (u.2 _ v)
    obtain ⟨k,p,s'⟩ := f i
    refine (tapeMeet_spec _ _ _).mpr ⟨z,(nameHit_mem d c t x).mpr ⟨start l m k,?_,s'⟩⟩
    intro t' p'
    obtain ⟨w',a'⟩ := (inputCell_spec _ _).mp p'
    obtain ⟨y',rfl⟩ := (IU882.C_spec _).mp w'
    rw [view_eq] at a'
    exact h y' ((agreeCyl a').mono (ll p (start_grows l r k)))
  have h : tapeSet M (missed d X j l m q) = M.empty := eqSub
    (fun t w => (s ((tapeSet_mem g.code t).mp w).2.2.1).elim) (subNil _)
  rw [h,d.m.1.2.1]

variable {J : N M → M.obj}

theorem at_table (w : wordTable M X J) (v : Num A i) : V A (fun t => J (i t)) := by
  rw [show (fun t => J (i t)) = (fun t => read M (wordGraph M J) (i t).v) from
    funext fun t => (w.2 _).symm]
  exact (V.const _).rd v.v

theorem missedD (w : wordTable M (ActualBorel M) J) (l : N M) (m : Nat)
    (u : Num A i) (s : V A f) (v : RV A y) :
    D A (fun t => missed d (J (i t)) (i t) l m (qRead M (f t)) (y t)) := by
  have g := at_table w u
  apply D.and (v.v.mem g)
  apply D.and ((qReadV s).mem (V.const _))
  apply D.allN
  apply D.exN
  have j := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.le j).and
    ((qReadV s.up.up).mem (postV d g.up.up u.up.up (cylD v.up.up (startV l m j))
      (observationV _ _ v.up.up))).neg

def missFamily (J : N M → M.obj) (l : N M) (m : Nat) (j : N M) (x : Real M) :=
  ∃ i : N M, missed d (J j) j l m (qRead M i.v) x

theorem miss_sequence (w : wordTable M (ActualBorel M) J) (l : N M) (m : Nat) :
    tapeSequence M (missFamily d J l m) := by
  intro Γ A i y u v
  apply D.exN
  exact missedD d w l m u.up (Num.norm (V.last A)).v v.up

def overflow (J : N M → M.obj) (l : N M) (m : Nat) (j : N M) :=
  overEvery (charged d (J j) j l m)

theorem overflow_sequence (w : wordTable M (ActualBorel M) J) (l : N M) (m : Nat) :
    tapeSequence M (overflow d J l m) := by
  intro Γ A i y u v
  apply D.allN
  apply D.exN
  have k := Num.norm (V.last A.up)
  have t : V A.up.up (fun t => riseRow (charged d (J (i t.1.1)) (i t.1.1) l m) (y t.1.1)) :=
    vgraph (V.const M.omega) (chargedV d m l (at_table w u.up.up.up) u.up.up.up
      (Num.norm (V.last A.up.up)) v.up.up.up)
  exact (qReadV (Num.norm (V.last A)).v).up.mem (vSumTo t k)

def core (J : N M → M.obj) (l : N M) (m : Nat) :=
  TapeMeet M (TapeMeet M (energyDomain d) (goodInputs d))
    (TapeMeet M (ClopenDiff M (IU882.C M) (tapeSet M (fun x => ∃ j, missFamily d J l m j x)))
      (ClopenDiff M (IU882.C M) (tapeSet M (fun x => ∃ j, overflow d J l m j x))))

theorem entry (w : wordTable M (ActualBorel M) J) (j : N M) : M.mem (J j) (ActualBorel M) := by
  rw [← w.2 j]
  exact w.1.2 _ j.ok

theorem core_full (ad : AD M) (w : wordTable M (ActualBorel M) J) (l : N M)
    (r : 0 < width M m) : fullEvent M d.μ (core d J l m) := by
  apply full_meet_event d.m (full_meet_event d.m (energy_domain d ad) (good_full d (data_readback d ad)))
  apply full_meet_event d.m
  · apply full_not_zero d.m
    apply null_ex d.m (miss_sequence d w l m)
    intro j
    exact null_ex (F:=fun i : N M => missed d (J j) j l m (qRead M i.v)) d.m
      (fun i v => missedD d w l m (Num.const j) i.v v)
      (fun _ => missed_null d ad (entry w j) j l r _)
  exact full_not_zero d.m (null_ex d.m (overflow_sequence d w l m)
    (fun j => energy_null d ad (entry w j) j l m))

end IU881.Freeze.Block

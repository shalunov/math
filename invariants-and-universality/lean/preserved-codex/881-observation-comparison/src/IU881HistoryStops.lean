import IU881NativeEnvelope
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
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

variable {J : N M → Real M → Prop}

def firstName (J : N M → Real M → Prop) (a : N M) (z : Real M) :=
  firstTest (fun i => J i z) a

theorem firstNameD (c : tapeSequence M J) (u : Num A i) (v : RV A y) :
    D A (fun t => firstName J (i t) (y t)) := by
  apply D.and (levelD u.lo u)
  apply D.and (c u v)
  apply D.allN
  have j := Num.norm (V.last A)
  exact (j.lt u.lo.up).imp (c (cylD (unwordD u).up j) v.up).neg

theorem firstName_test (c : tapeSequence M J) (e : ∀ i, BTest M (J i)) (a : N M) :
    BTest M (firstName J a) := by
  have t : tapeSequence M (fun j z => j < lo a → ¬ J (Cyl (unword a) j) z) :=
    fun j v => (j.lt (Num.const _)).imp (c (cylD (RV.const _) j) v).neg
  exact (test_const M (Level (lo a) a)).conj ((e a).conj (test_all t
    (fun j => (test_const M _).implies (e _).neg)))

def nameStop (J : N M → Real M → Prop) (a : N M) :=
  historyEvent d a (tapeSet M (firstName J a))

theorem nameStop_table (c : tapeSequence M J) (e : ∀ i, BTest M (J i)) :
    wordTable M (ActualBorel M) (nameStop d J) := by
  have a := Num.norm (V.root M)
  apply word_table (vTapeMeet (inputCellV a)
    (obsPullV _ _ (vcut (V.const _) (firstNameD c a.up (RV.view (V.last _))))))
  exact fun i => history_borel d i (firstName_test c e i).borel

theorem nameStop_mem (c : tapeSequence M J) (e : ∀ i, BTest M (J i)) (a : N M) (x : Real M) :
    M.mem x.v (nameStop d J a) ↔ a = Cyl x (lo a) ∧
      Machine.Smallest (fun i => J (Cyl x i) (observes d x)) (lo a) := by
  rw [nameStop,history_mem,tapeSet_real (firstName_test c e a).code]
  constructor
  · rintro ⟨u,v⟩
    have b := (canonical_word v.1 x).mp u
    refine ⟨b,(firstTest_cyl (fun i => J i (observes d x)) x (lo a)).mp ?_⟩
    exact b ▸ v
  rintro ⟨u,v⟩
  have y := (firstTest_cyl (fun i => J i (observes d x)) x _).mpr v
  exact ⟨u.symm ▸ own x (lo a),u.symm ▸ y⟩

theorem nameStop_disjoint (c : tapeSequence M J) (e : ∀ i, BTest M (J i)) :
    DisjointRoster M (wordGraph M (nameStop d J)) := by
  intro i j w t s
  have h := nameStop_table d c e
  obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp (h.1.2 _ i.ok)).1 _ s.1)
  rw [h.2,h.2,nameStop_mem d c e,nameStop_mem d c e] at s
  exact ne_of_lt w (s.1.1.trans ((congrArg (Cyl x) (s.1.2.eq s.2.2)).trans s.2.1.symm))

def nameHit (J : N M → Real M → Prop) := RosterUnion M (wordGraph M (nameStop d J))

theorem nameHit_borel (c : tapeSequence M J) (e : ∀ i, BTest M (J i)) :
    M.mem (nameHit d J) (ActualBorel M) :=
  (actualBorel_sigma M).2.2.2 _ (nameStop_table d c e).1

theorem nameHit_mem (c : tapeSequence M J) (e : ∀ i, BTest M (J i)) (x : Real M) :
    M.mem x.v (nameHit d J) ↔ ∃ i, J (Cyl x i) (observes d x) := by
  have v : M.mem x.v (IU882.C M) := (M.power_spec _ _).mpr x.sub
  rw [nameHit,rosterUnion_spec,and_iff_right v]
  simp only [(nameStop_table d c e).2,nameStop_mem d c e]
  constructor
  · rintro ⟨i,_,h⟩
    exact ⟨_,h.1⟩
  intro h
  obtain ⟨i,u⟩ := Machine.least (P:=fun k => J (Cyl x k) (observes d x))
    (c (cylD (RV.const _) (Num.norm (V.root M))) (RV.const _)) h
  exact ⟨Cyl x i,by rw [show lo (Cyl x i) = i from by rw [Cyl,lo_tab]]; exact ⟨rfl,u⟩⟩

end IU881.Freeze

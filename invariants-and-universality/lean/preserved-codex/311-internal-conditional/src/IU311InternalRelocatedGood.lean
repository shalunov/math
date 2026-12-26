import IU311InternalGlobalRosters

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 7700

variable {d f layout x a b p q h : M.obj}

def rosterMapped (M : Model.{u}) (n : N M) (p h : M.obj) :=
  tab M n.v (fun i => read M h (read M p i))

theorem rosterMapped_spec (n : N M) (p h : M.obj) :
    On M n.v (rosterMapped M n p h) ∧
      ∀ i, M.mem i n.v → read M (rosterMapped M n p h) i = read M h (read M p i) := tab_spec _ (by obj311)

theorem rosterMapped_valid {n : N M} {p s : M.obj} (iso : SameMarkedValues M d layout a b p q h)
    (r : FiniteRoster M a n s) :
    FiniteRoster M b n (rosterMapped M n s h) := by
  obtain ⟨on,e⟩ := rosterMapped_spec n s h
  refine ⟨on,?_,?_⟩
  · intro i j hi hj he
    rw [e _ hi,e _ hj] at he
    exact r.inj _ _ hi hj (iso.inject _ _ ((r.range _).mpr ⟨i,hi,rfl⟩) ((r.range _).mpr ⟨j,hj,rfl⟩) he)
  · intro z
    refine (iso.onto z).trans ⟨?_,?_⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨k,hk,rfl⟩ := (r.range i).mp hi
      exact ⟨k,hk,e _ hk⟩
    · rintro ⟨i,hi,eq⟩
      exact ⟨read M s i,(r.range _).mpr ⟨i,hi,rfl⟩,(e _ hi).symm.trans eq⟩

theorem rosterMapped_board {n : N M} {p s : M.obj} (iso : SameMarkedValues M d layout a b p q h)
    (r : FiniteRoster M a n s) :
    rosterEncode M n s p = rosterEncode M n (rosterMapped M n s h) q := by
  apply On.ext (rosterEncode_spec _).1 (rosterEncode_spec _).1
  intro i hi
  rw [(rosterEncode_spec _).2 i hi,(rosterEncode_spec _).2 i hi,(rosterMapped_spec _ _ _).2 i hi]
  exact (iso.value _ ((r.range _).mpr ⟨i,hi,rfl⟩)).symm

def RelocatedGood (M : Model.{u}) (d layout G x : M.obj) :=
  ∀ a p, Small M a → M.sub a d → ArrayOn M a p → Injects M a p →
    (∀ i, M.mem i a → ∃ j, M.mem j d ∧ read M x j = read M p i ∧
      read M layout j = read M layout i) →
    ∀ j : N M, let b := finiteComplement M d a
      OpenRel M b M.empty (tailSet M d a b p (read M G j.v)) ∧
      DenseRel M b M.empty (tailSet M d a b p (read M G j.v))

/-- Section genericity survives every internally finite color-preserving
relocation of the actual source points. The one residual bank contains
all ordered finite source rosters and all target finite tests. -/
theorem relocated_good_generic {G : M.obj} (fi : Injects M d f)
    (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (gt : Tests M d M.empty G) :
    Residual M d M.empty (fun x => Injects M d x → RelocatedGood M d layout G x) := by
  have T := all_ordered_rosters_generic (T:=projectionTable M d f G) fi fn'
    (projectionTable_open_dense gt)
  refine T.mono fun x hx yes inj a p small sub pa ip leg j => ?_
  let b := finiteComplement M d a
  have split := complement_splits sub
  refine ⟨tail_open split pa (gt.2 j).1,?_⟩
  obtain ⟨n,ro,r⟩ := finite_roster small
  rcases casesN n with zero|⟨m,hm⟩
  · subst n
    have ea : a = M.empty := M.ext _ _ fun z =>
      ⟨fun h => by
        obtain ⟨i,hi,_⟩ := (r.range z).mp h
        exact (M.empty_spec _ hi).elim,
       fun h => (M.empty_spec _ h).elim⟩
    exact empty_mark_tail_dense ea (gt.2 j).2
  · subst n
    obtain ⟨c,h,iso⟩ := extract_source_mark hx.1 inj small sub pa ip leg
    have rc := rosterMapped_valid iso r
    have ce := rosterMapped_board iso r
    have cs := small.image (f:=read M h) ((V.const h).rd (V.root M)) (b:=c) iso.onto
    apply density_of_all_projections fi fn' sub pa
    intro k hk
    have l := yes c (rosterMapped M (S m) ro h) m (cp (slotRosterWord M f ro (S m)) (cp j k)) cs iso.bSub rc
    rw [projectionTable_read,← ce] at l
    exact projectionTest_recovers fi fn' small sub r pa j k hk l

end IU311Internal

#print axioms IU311Internal.relocated_good_generic

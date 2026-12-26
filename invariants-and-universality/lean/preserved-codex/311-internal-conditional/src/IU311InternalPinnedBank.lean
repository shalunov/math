import IU311InternalReservePool

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2650000
set_option maxRecDepth 8600

def pinnedBank (M : Model.{u}) (d a p G : M.obj) :=
  tab M M.omega (fun j => tailSet M (plusSet M a d) a d p (read M G j))

theorem pinnedBank_read (d a p G : M.obj) (j : N M) :
    read M (pinnedBank M d a p G) j.v = tailSet M (plusSet M a d) a d p (read M G j.v) :=
  (tab_spec _ (vTail (V.const _) (V.const _) (V.const _) (V.const _) ((V.const G).rd (V.root M)))).2 _ j.ok

theorem pinnedBank_on (d a p G : M.obj) : On M M.omega (pinnedBank M d a p G) :=
  (tab_spec _ (vTail (V.const _) (V.const _) (V.const _) (V.const _) ((V.const G).rd (V.root M)))).1

theorem split_tail_complement {d a b : M.obj} (sp : Split M d a b) :
    finiteComplement M d a = b := by
  apply M.ext
  intro i
  rw [mem_finiteComplement]
  exact ⟨fun ⟨hd,ha⟩ => ((sp.1 _).mp hd).resolve_left ha,
    fun h => ⟨sp.right _ h,fun e => sp.2 i e h⟩⟩

theorem DenseRel.congr_fits {d U Vv : M.obj} (den : DenseRel M d M.empty U)
    (eq : ∀ x, Fits M d M.empty x → (M.mem x Vv ↔ M.mem x U)) :
    DenseRel M d M.empty Vv := by
  intro x hx a ha sub n
  obtain ⟨y,hy,c,e⟩ := den _ hx _ ha sub n
  exact ⟨_,hy,c,(eq _ hy).mpr e⟩

theorem tail_compose_iff {d a r b s x y z U : M.obj} (sp1 : Split M d a r) (sp2 : Split M r b s)
    (hx : ArrayOn M a x) (hy : ArrayOn M b y) (hz : ArrayOn M s z) :
    M.mem z (tailSet M r b s y (tailSet M d a r x U)) ↔
      M.mem z (tailSet M d (plusSet M a b) s (plusSet M x y) U) := by
  rw [tail_iff hz,tail_iff (sp2.fits hy hz).1,tail_iff hz,combine_glues sp1 sp2 hx hy]

/-- Reserve pool zero and specialize each large-layout test to its
chosen real. This proves genuine genericity for every finite mark
using only the later pools of the *same* copy, not a new copy at z. -/
theorem pinned_bank_same_raw {d G P K : M.obj} (ne : ¬ M.mem M.empty d)
    (raw : Raw M P K) (good : RawGoodSections M (widerDomain M d) G P) (r : Real M) :
    let x := view M (read M (firstPool M P) r.v)
    let a := M.singleton M.empty
    let p := oneBoard M M.empty x
    Tests M d M.empty (pinnedBank M d a p G) ∧
      RawGoodSections M d (pinnedBank M d a p G) (laterPools M P) := by
  let x := view M (read M (firstPool M P) r.v)
  let a := M.singleton M.empty
  let p := oneBoard M M.empty x
  let W := widerDomain M d
  have sp : Split M W a d := extra_split ne
  have ap : ArrayOn M a p := (oneBoard_valid _ _).1
  have rq : M.mem r.v (Cantor M) := (real_iff _ _).mpr ⟨r,rfl⟩
  have xv : x.v = read M (firstPool M P) r.v := by
    have h := (raw.runs 0).2.2.1 _ rq
    obtain ⟨u,u'⟩ := (real_iff _ _).mp h
    unfold x firstPool
    rw [u',view_eq]
  have Pmem (i) (hi : M.mem i a) : InPool M P (read M p i) := by
    have e := (singleton_iff _ _).mp hi
    rw [e,singleton_read,xv]
    exact in_first_in_original rq rfl
  have apinj : Injects M a p := fun i j hi hj _ => ((singleton_iff _ _).mp hi).trans ((singleton_iff _ _).mp hj).symm
  refine ⟨⟨pinnedBank_on _ _ _ _,fun j => ?_⟩,?_⟩
  · have t := good a p (small_one _) sp.left ap Pmem apinj j
    rw [split_tail_complement sp] at t
    rw [pinnedBank_read]
    exact t
  · intro c y cs cd ar localPool inj j
    let s := finiteComplement M d c
    have sp2 : Split M d c s := complement_splits cd
    have dis (i) (hi : M.mem i a) : ¬ M.mem i c := fun h => sp.2 i hi (cd _ h)
    obtain ⟨ay,old,new⟩ := plus_array ap ar dis
    have merged := combine_splits sp sp2
    have inUnion (i) (hi : M.mem i (plusSet M a c)) : InPool M P (read M (plusSet M p y) i) := by
      rcases (plus_mem _ _ _ _).mp hi with h|h
      · rw [old _ h]; exact Pmem _ h
      · rw [new _ h]; exact in_later_in_original (localPool _ h)
    have separate (i k : M.obj) (hi : M.mem i a) (hk : M.mem k c) :
        read M (plusSet M p y) k ≠ read M (plusSet M p y) i := by
      rw [new _ hk,old _ hi,(singleton_iff _ _).mp hi,singleton_read,xv]
      exact first_later_separate raw rq (localPool _ hk)
    have injAll : Injects M (plusSet M a c) (plusSet M p y) := by
      intro i k hi hk eq
      rcases (plus_mem _ _ _ _).mp hi with h|h <;> rcases (plus_mem _ _ _ _).mp hk with e|e
      · exact apinj _ _ h e ((old _ h).symm.trans (eq.trans (old _ e)))
      · exact (separate i k h e eq.symm).elim
      · exact (separate k i e h eq).elim
      · exact inj _ _ h e ((new _ h).symm.trans (eq.trans (new _ e)))
    have use := good _ _ ((small_one M.empty).union cs) merged.left ay inUnion injAll j
    rw [split_tail_complement merged] at use
    rw [pinnedBank_read]
    exact ⟨use.1.congr_fits (fun z hz => tail_compose_iff sp sp2 ap ar hz.1),
      use.2.congr_fits (fun z hz => tail_compose_iff sp sp2 ap ar hz.1)⟩

end IU311Internal

#print axioms IU311Internal.pinned_bank_same_raw

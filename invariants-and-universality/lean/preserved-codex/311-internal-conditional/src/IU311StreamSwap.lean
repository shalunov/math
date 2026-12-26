import IU311Move
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

def Rich (M : Model.{u}) (d layout : M.obj) :=
  ∀ i, M.mem i d → ∀ b, Small M b → ∃ j, M.mem j d ∧ ¬ M.mem j b ∧
    read M layout j = read M layout i

theorem stream_rich {d layout : M.obj} (h : ∀ i, M.mem i d →
    ∀ k : N M, M.mem (M.ordered (read M layout i) k.v) d ∧
      read M layout (M.ordered (read M layout i) k.v) = read M layout i) :
    Rich M d layout := by
  intro i hi b hb
  obtain ⟨n,hn⟩ := hb.bound (fun k => M.ordered (read M layout i) k.v)
    (by obj311) (fun _ _ e => N.ext (op_inj e).2)
  exact ⟨_,(h i hi n).1,hn n (refl n),(h i hi n).2⟩

theorem movable {d u layout : M.obj} (hm : Mark M d u) (rich : Rich M d layout) :
    Movable M d u layout := by
  obtain ⟨hu,p,hp,hs⟩ := hm
  obtain ⟨c,hc,_,rfl⟩ := mark_domain hp hu hs
  obtain ⟨on,_⟩ := tab_spec c (f:=read M p) (by obj311)
  intro a ha ad
  let r := cut M a (fun i => ¬ M.mem i c)
  have er (i) : M.mem i r ↔ M.mem i a ∧ ¬ M.mem i c := mem_cut _ (by obj311) _
  have ra : M.sub r a := fun i hi => ((er i).mp hi).1
  obtain ⟨s,_,es⟩ := map_exists r
    (f:=fun i => cut M d (fun j => read M layout j = read M layout i)) (by obj311)
  have ts (i) (hi : M.mem i r) (j) : M.mem j (read M s i) ↔
      M.mem j d ∧ read M layout j = read M layout i := by
    rw [es i hi]
    exact mem_cut _ (by obj311) _
  obtain ⟨g,_,inj,fit⟩ := finite_packing (domains:=s) (ha.subset ra) (ha.union hc) (by
    intro i hi b hb
    obtain ⟨j,hj,ne,he⟩ := rich i (ad _ (ra _ hi)) b hb
    exact ⟨_,(ts i hi j).mpr ⟨hj,he⟩,ne⟩)
  let R := fun j i => M.mem i r ∧ read M g i = j
  let flip := fun j => if M.mem j r then read M g j
    else if ∃ i, R j i then pick M.empty (R j) else j
  obtain ⟨f,hf,ef⟩ := map_exists d (f:=flip)
    (by unfold flip R; repeat' first | with_reducible apply V.ite | with_reducible apply V.pick | step311)
  have go (i) (hi : M.mem i r) : read M f i = read M g i := by
    rw [ef _ (ad _ (ra _ hi))]
    exact ite_eq_left hi
  have ok (i) (hi : M.mem i r) := (ts _ hi _).mp (fit _ hi).1
  have out (i) (hi : M.mem i r) : ¬ M.mem (read M g i) a :=
    fun h => (fit _ hi).2 ((plus_mem _ _ _ _).mpr (.inl h))
  have back (i) (hi : M.mem i r) : read M f (read M g i) = i := by
    rw [ef _ (ok i hi).1]
    unfold flip
    rw [ite_eq_right (show ¬ M.mem (read M g i) r from fun h => out _ hi (ra _ h)),
      ite_eq_left (show ∃ j, R (read M g i) j from ⟨i,hi,rfl⟩)]
    exact pick_spec ⟨hi,rfl⟩ fun _ h => inj _ _ h.1 hi h.2
  have cases (j) (hj : M.mem j d) :
      M.mem (read M f j) d ∧ read M f (read M f j) = j ∧
        read M layout (read M f j) = read M layout j := by
    by_cases e : M.mem j r
    · rw [go _ e,back _ e]
      exact ⟨(ok _ e).1,rfl,(ok _ e).2⟩
    by_cases ex : ∃ i, R j i
    · obtain ⟨i,hi,rfl⟩ := ex
      rw [back _ hi,go _ hi]
      exact ⟨ad _ (ra _ hi),rfl,(ok _ hi).2.symm⟩
    have fix : read M f j = j := by
      rw [ef _ hj]
      unfold flip
      rw [ite_eq_right e,ite_eq_right ex]
    rw [fix,fix]
    exact ⟨hj,rfl,rfl⟩
  refine ⟨f,⟨hf,fun i hi => (cases _ hi).1,fun i hi => (cases _ hi).2.1,
    fun i hi => (cases _ hi).2.2,?_⟩,?_⟩
  · intro i y hy
    obtain ⟨j,hj,e⟩ := (on _).mp hy
    obtain ⟨rfl,_⟩ := op_inj e
    obtain ⟨l,hl,eq'⟩ := (hp.1 _).mp (hs _ hy)
    have di := (op_inj eq').1.symm ▸ hl
    rw [ef i di]
    unfold flip
    have ne : ¬ ∃ k, R i k := by
      rintro ⟨k,hk,rfl⟩
      exact (fit _ hk).2 ((plus_mem _ _ _ _).mpr (.inr hj))
    rw [ite_eq_right (show ¬ M.mem i r from fun h => ((er _).mp h).2 hj),ite_eq_right ne]
  · intro i hi he
    by_cases ci : M.mem i c
    · exact ⟨_,(on _).mpr ⟨_,ci,rfl⟩⟩
    have hi' := (er i).mpr ⟨hi,ci⟩
    rw [go _ hi'] at he
    exact (out _ hi' he).elim

end IU311Internal

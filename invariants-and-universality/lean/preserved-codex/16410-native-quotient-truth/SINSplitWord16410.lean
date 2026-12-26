import SINJoinWord16410
import SINCostUpper16410

/-! Actual contiguous intervals cut out of a model-internal finite word.
Every internal endpoint at or above the start has a unique offset;
therefore after removing a pivot the tail has a true finite domain. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4600000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

theorem nat_offset_onto_tail {n f : M.obj} (F : NatOffset M n f) (hn : M.mem n M.omega)
    {x : M.obj} (hx : M.mem x M.omega) (tail : ¬M.mem x n) :
    ∃ i, M.mem i M.omega ∧ M.atPair f i x := by
  let P x := ¬M.mem x n → ∃ i, M.mem i M.omega ∧ M.atPair f i x
  have all : ∀ x, M.mem x M.omega → P x := by
    refine M.induct (push n (push M.omega (M.env f)))
      (fun s => ¬M.mem (s 0) (s 1) → ∃ i, M.mem i (s 2) ∧ M.atPair (s 3) i (s 0))
      (by sets16410) ?_ ?_
    · change P M.empty
      intro notMem
      have zero := M.laws.infinity.1.1
      rcases M.omega_ord.2.2 _ _ zero hn with e|l|g
      · exact ⟨M.empty,zero,Eq.mp (congrArg (M.atPair f M.empty) (F.start.trans e.symm)) (F.map.2 _ zero).2⟩
      · exact (notMem l).elim
      · exact (M.laws.empty_spec _ g).elim
    · intro x hx ih
      change P x at ih
      change P (M.succ x)
      intro outside
      have succNat := M.laws.infinity.1.2 x hx
      by_cases old : M.mem x n
      · rcases M.omega_ord.2.2 _ _ succNat hn with e|l|g
        · have zero := M.laws.infinity.1.1
          exact ⟨M.empty,zero,Eq.mp (congrArg (M.atPair f M.empty) (F.start.trans e.symm)) (F.map.2 _ zero).2⟩
        · exact (outside l).elim
        · rcases (M.mem_succ x n).mp g with h|e
          · exact (not_self M _ (M.omega_ord.2.1 _ hn _ old _ h)).elim
          · exact (not_self M _ (e ▸ old)).elim
      · obtain ⟨i,hi,eq⟩ := ih old
        have step := (F.step i hi).trans (congrArg M.succ (map_at F.map eq))
        exact ⟨_,M.laws.infinity.1.2 _ hi,step ▸ (F.map.2 _ (M.laws.infinity.1.2 _ hi)).2⟩
  exact all x hx tail

theorem nat_offset_suffix_length {n f m : M.obj} (F : NatOffset M n f)
    (hn : M.mem n M.omega) (hm : M.mem m M.omega) (h : n = m ∨ M.mem n m) :
    ∃ k, M.mem k M.omega ∧ M.app f k = m := by
  have notLeft : ¬M.mem m n := by
    intro bad
    rcases h with e|l
    · exact not_self M m (e ▸ bad)
    · exact not_self M m (M.omega_ord.2.1 _ hm _ l _ bad)
  obtain ⟨k,hk,fk⟩ := nat_offset_onto_tail F hn hm notLeft
  exact ⟨k,hk,map_at F.map fk⟩

theorem restrict_map {A n m f : M.obj} (F : M.Map f m A) (nm : M.sub n m) :
    ∃ g, M.Map g n A ∧ ∀ i, M.mem i n → M.app g i = M.app f i := by
  obtain ⟨r,hr⟩ := M.relate n A (M.env f) (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  obtain ⟨rm,read⟩ := Rel.map hr (fun i hi => ⟨_,(F.2 _ (nm i hi)).1,(F.2 _ (nm i hi)).2,
    fun _ _ b => (map_at F b).symm⟩)
  exact ⟨r,rm,fun i hi => (map_at F (read i hi)).symm⟩

theorem shift_restrict_map {A n k m f h : M.obj} (F : NatOffset M n f)
    (hk : M.mem k M.omega) (hm : M.app f k = m) (H : M.Map h m A) :
    ∃ g, M.Map g k A ∧ ∀ i, M.mem i k → M.app g i = M.app h (M.app f i) := by
  obtain ⟨r,hr⟩ := M.relate k A (push f (M.env h))
    (fun s => ∃ j, M.atPair (s 2) (s 0) j ∧ M.atPair (s 3) j (s 1)) (by sets16410)
  change M.Rel k A r (fun i y => ∃ j, M.atPair f i j ∧ M.atPair h j y) at hr
  have dom (i) (hi : M.mem i k) : M.mem (M.app f i) m :=
    hm ▸ (nat_offset_order F (M.omega_ord.1 _ hk _ hi) hk).mp hi
  obtain ⟨rm,read⟩ := Rel.map hr (fun i hi => by
    have iω := M.omega_ord.1 _ hk _ hi
    have j := dom i hi
    refine ⟨_,(H.2 _ j).1,⟨_,(F.map.2 i iω).2,(H.2 _ j).2⟩,?_⟩
    rintro y _ ⟨j,ij,jy⟩
    have e := map_at F.map ij
    subst j
    exact (map_at H jy).symm)
  exact ⟨r,rm,fun i hi => by
    obtain ⟨j,ij,jy⟩ := read i hi
    exact (map_at H jy).symm.trans ((congrArg (M.app h) (map_at F.map ij)).symm)⟩

/-- Prefix plus shifted suffix reconstruct the very same supplied
internal word, not a new unconstrained representative. -/
theorem split_existing_map {A n m f : M.obj} (hn : M.mem n M.omega) (hm : M.mem m M.omega)
    (h : n = m ∨ M.mem n m) (F : M.Map f m A) :
    ∃ k offset l r, M.mem k M.omega ∧ NatOffset M n offset ∧ M.app offset k = m ∧
      M.Map l n A ∧ M.Map r k A ∧ JoinedMap M A n k offset l r f := by
  have sub : M.sub n m := h.elim (fun e _ hx => e ▸ hx)
    (fun l => M.omega_ord.2.1 _ hm _ l)
  obtain ⟨g,off⟩ := nat_offset_exists hn
  obtain ⟨k,hk,e⟩ := nat_offset_suffix_length off hn hm h
  obtain ⟨L,lm,lRead⟩ := restrict_map F sub
  obtain ⟨R,rm,rRead⟩ := shift_restrict_map off hk e F
  exact ⟨k,g,L,R,hk,off,e,lm,rm,⟨e.symm ▸ F,fun i hi => (lRead i hi).symm,
    fun i hi => (rRead i hi).symm⟩⟩

end IU16410.SINMetric

#print axioms IU16410.SINMetric.nat_offset_onto_tail
#print axioms IU16410.SINMetric.nat_offset_suffix_length
#print axioms IU16410.SINMetric.split_existing_map

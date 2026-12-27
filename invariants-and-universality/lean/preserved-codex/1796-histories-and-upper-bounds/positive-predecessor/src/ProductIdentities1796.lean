import ProductTopology1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

variable {Q Z W : M.obj}

/-- Compose an internal assignment, letter sequence or scan with a true
    coordinate evaluation, retaining a single graph in M. -/
theorem coord_post {H : GroupCode M} {d f A : M.obj} (R : Restricted G k Z)
    (z : M.mem (diagram H d) Z) (m : M.Map f A G.carrier) :
    ∃ g, M.Map g A H.carrier ∧ ∀ j, M.mem j A →
      M.app g j = M.app (M.app f j) (diagram H d) := by
  obtain ⟨r,c⟩ := M.relate A H.carrier (push f (M.env (diagram H d)))
    (fun s => ∃ x, M.atPair (s 2) (s 0) x ∧ M.atPair x (s 3) (s 1)) (by sets16410)
  change M.Rel A H.carrier r (fun j a => ∃ x, M.atPair f j x ∧ M.atPair x (diagram H d) a) at c
  obtain ⟨g,h,v⟩ := ZFCModel.select c (fun j hj => by
    have b := (R.sections _).mp (m.2 _ hj).1
    exact ⟨_,b.2.1 _ _ z,_,(m.2 _ hj).2,(b.1.2 _ z).2⟩)
  refine ⟨g,h,fun j hj => ?_⟩
  obtain ⟨x,e,hit⟩ := v j hj
  rw [← map_at m e] at hit
  exact (map_at ((R.sections _).mp (m.2 _ hj).1).1 hit).symm

theorem restricted_words (L : Family M k Q Z) (R : Restricted G k Z)
    (all : ∀ (H : GroupCode M) d, M.mem (diagram H d) Z → Satisfies H W) :
    Satisfies G W := by
  rintro n v s w hn hv hs a l x ha hl h ⟨p,scan,px⟩
  apply section_ext L R.sections (pair_domain scan.map px).2 G.unit_mem
  intro H d z
  rw [R.neutral _ _ z]
  obtain ⟨A,ma,ea⟩ := coord_post G R z ha
  obtain ⟨B,mb,eb⟩ := coord_post G R z hl
  obtain ⟨C,mc,ec⟩ := coord_post G R z scan.map
  have letters : Letters M H.inv n v s A B := by
    apply (letter_iff H hv ma mb).mpr
    intro i hi
    have c := (letter_iff G hv ha hl).mp h _ hi
    rw [ea _ (hv.2 _ hi).1,eb _ hi]
    constructor
    · intro neg
      rw [c.1 neg,R.inverse _ (ha.2 _ (hv.2 _ hi).1).1 _ _ z]
    · intro yes
      rw [c.2 yes]
  have up (i) (hi : M.mem i n) : M.mem (M.succ i) (M.succ n) := by
    have si := M.laws.infinity.1.2 _ (M.omega_ord.1 _ hn _ hi)
    rcases M.omega_ord.2.2 _ _ si hn with e|lt|gt
    · exact (M.mem_succ _ _).mpr (.inr e)
    · exact (M.mem_succ _ _).mpr (.inl lt)
    · rcases (M.mem_succ _ _).mp gt with lt|e
      · exact (not_self M _ (M.omega_ord.2.1 _ hn _ hi _ lt)).elim
      · exact (not_self M _ (e ▸ hi)).elim
  have sc : WordScan H B n C := by
    refine ⟨mc,?_,?_⟩
    · have zero : M.mem M.empty (M.succ n) := by
        rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hn with e|lt|gt
        · exact (M.mem_succ _ _).mpr (.inr e)
        · exact (M.mem_succ _ _).mpr (.inl lt)
        · exact (M.laws.empty_spec _ gt).elim
      rw [ec _ zero,scan.start,R.neutral _ _ z]
    · intro i hi
      have ik : M.mem i (M.succ n) := (M.mem_succ _ _).mpr (.inl hi)
      rw [ec _ (up _ hi),ec _ ik,eb _ hi,scan.step _ hi,
        R.product _ _ (scan.map.2 _ ik).1 (hl.2 _ hi).1 _ _ z]
  have c := (pair_domain scan.map px).1
  have val := ec _ c
  rw [map_at scan.map px] at val
  exact all _ _ z _ _ _ w hn hv hs A B _ ma mb letters ⟨C,sc,val ▸ (mc.2 _ c).2⟩

end IU1796.Ground

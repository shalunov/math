import IU11121AlephGraph
/-! Build the actual aleph constants by internal Replacement. The least
missing infinite cardinal gives the next value also at limit indices. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 2048
open IU16410 IU16410.CohenRealization IU16410.CohenRealization.Weak
namespace IU11121.Extension
variable {M : Sets.{0}}

def enumRel (M : Sets.{0}) : Weak.Relation M := fun s => Value M (s 0)

theorem dEnum (L : ValOperations M) : Coded M (enumRel M) :=
  fun ι => dValue L (ι 0)

theorem run_step (L : Basic M) {a i : M.obj} (ha : M.Ordinal a) (ia : M.mem i a)
    (ih : ∀ j, M.mem j i → ∃ d, Value M M.omega j d) :
    ∃ c, Value M M.omega i c := by
  let law := L.toFragment
  have total (j) (ji : M.mem j i) : ∃! d, Value M M.omega j d := by
    obtain ⟨d,jd⟩ := ih _ ji
    exact ⟨d,jd,fun _ t => unique_index law ha _ (ha.1 i ia j ji) _ _ t jd⟩
  obtain ⟨φ,hφ⟩ := dValue L.toValOperations 2 1 0
  obtain ⟨B,b⟩ := L.replacement φ (env M.omega) i (by
    intro j ji
    obtain ⟨d,jd,u⟩ := total j ji
    exact ⟨d,(hφ _).mpr jd,fun _ h => u _ ((hφ _).mp h)⟩)
  have read (d) : M.mem d B ↔ ∃ j, M.mem j i ∧ Value M M.omega j d :=
    (b d).trans (exists_congr fun _ => and_congr_right fun _ => hφ _)
  obtain ⟨c,ic,absent,small⟩ := omitted L B
  have sm (d) : (M.InfiniteCard d ∧ M.mem d c) ↔ M.mem d B := by
    refine ⟨fun h => small _ h.1 h.2,fun h => ?_⟩
    obtain ⟨j,ji,jd⟩ := (read _).mp h
    obtain ⟨id,sub⟩ := initial_segment law ha (ha.1 _ ia _ ji) jd
    refine ⟨id,?_⟩
    rcases weak_compare_ord law id.1.1 ic.1.1 with e|dc|cd
    · exact (absent (e ▸ h)).elim
    · exact dc
    · obtain ⟨k,kj,kc⟩ := (sub c).mp ⟨ic,cd⟩
      exact (absent ((read _).mpr ⟨k,ha.2.1 _ ia _ ji _ kj,kc⟩)).elim
  obtain ⟨f,hf,eq⟩ := functional_graph law i B (dEnum L.toValOperations)
    (env M.omega) total (fun j d ji jd => (read _).mpr ⟨j,ji,jd⟩)
  let g := adjoin M f (M.ordered i c)
  have get (j d) : M.atPair g j d ↔ (M.mem j i ∧ Value M M.omega j d) ∨ j = i ∧ d = c := by
    apply (adjoin_iff law _ _ _).trans
    constructor
    · rintro (e|e)
      · have ji := (hf.fields L.toValOperations e).1
        exact .inl ⟨ji,(eq j ji _).mp e⟩
      · exact .inr (L.toValOperations.ordered_injective e)
    · rintro (⟨ji,v⟩|⟨rfl,rfl⟩)
      · exact .inl ((eq _ ji _).mpr v)
      · exact .inr rfl
  have get' (j) (ji : M.mem j i) (d) : M.atPair g j d ↔ Value M M.omega j d :=
    (get _ _).trans ⟨fun e => e.elim And.right
      (fun k => (not_self law i (k.1 ▸ ji)).elim),fun v => .inl ⟨ji,v⟩⟩
  have dom (j) (ji : M.mem j i) : ∃ d, M.atPair g j d := by
    obtain ⟨d,jd⟩ := ih _ ji
    exact ⟨d,(get' j ji d).mpr jd⟩
  refine ⟨c,g,?_,(get _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro j d e
  rcases (get _ _).mp e with ⟨ji,jd⟩|⟨rfl,rfl⟩
  · have sub := ha.2.1 _ ia _ ji
    obtain ⟨id,ss⟩ := initial_segment law ha (ha.1 _ ia _ ji) jd
    exact ⟨id,fun k kj => dom k (sub k kj),fun u => (ss u).trans
      (exists_congr fun k => and_congr_right fun kj => (get' k (sub k kj) u).symm)⟩
  · exact ⟨ic,dom,fun u => (sm u).trans ((read u).trans
      (exists_congr fun k => and_congr_right fun kj => (get' k kj u).symm))⟩

theorem complete_run (L : Basic M) {a : M.obj} (ha : M.Ordinal a) :
    ∀ i, M.mem i a → ∃ c, Value M M.omega i c :=
  minimalIndex L.toFragment ha (P := fun w i => ∃ c, Value M w i c)
    (D.some (dValue L.toValOperations 2 1 0)) (fun _ => run_step L ha)

theorem aleph_exists (L : Basic M) {a : M.obj} (ha : M.Ordinal a) : ∃ c, M.IsAleph a c := by
  let law := L.toFragment
  have hs := succ_ord law ha
  have h := (weak_mem_succ law a a).mpr (.inr rfl)
  obtain ⟨c,hc⟩ := complete_run L hs _ h
  obtain ⟨ic,ss⟩ := initial_segment law hs h hc
  have total (j) (ji : M.mem j a) : ∃! d, Value M M.omega j d := by
    obtain ⟨d,jd⟩ := complete_run L ha _ ji
    exact ⟨d,jd,fun _ t => unique_index law ha _ ji _ _ t jd⟩
  obtain ⟨f,hf,eq⟩ := functional_graph law a c (dEnum L.toValOperations) (env M.omega)
    total (fun j d ji jd => ((ss d).mpr ⟨j,ji,jd⟩).2)
  have m := hf.toMap L.toValOperations
  have lab (i) (ia : M.mem i a) : Value M M.omega i (M.app f i) := (eq _ ia _).mp (m.2 _ ia).2
  have lt (i j) (ia : M.mem i a) (ja : M.mem j a) (ij : M.mem i j) :
      M.mem (M.app f i) (M.app f j) :=
    (((initial_segment law ha ja (lab j ja)).2 _).mpr ⟨_,ij,lab i ia⟩).2
  refine ⟨c,ic,f,m,fun i j ia ja => ⟨lt i j ia ja,?_⟩,fun d => ?_⟩
  · intro e
    rcases ha.2.2 i j ia ja with rfl|ij|ji
    · exact (not_self law _ e).elim
    · exact ij
    · have t := (initial_segment law ha ia (lab i ia)).1.1.1.1
      exact (not_self law _ (t _ (lt j i ja ia ji) _ e)).elim
  · constructor
    · rintro ⟨dc,id⟩
      obtain ⟨j,ja,jd⟩ := (ss d).mp ⟨id,dc⟩
      exact ⟨j,ja,unique_index law ha j ja _ _ (lab j ja) jd⟩
    · rintro ⟨j,ja,rfl⟩
      have t := (ss _).mpr ⟨j,ja,lab j ja⟩
      exact ⟨t.2,t.1⟩

end IU11121.Extension

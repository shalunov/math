import IU13BGmSepGames

/-! At stage n the Baire coordinate is available through index n.
All five binary tapes are tested strictly before n. An emission at time
z below n must occur among the first n values of the enumeration. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {e u v a b f n : M.obj}

def Stage (M : ZFCModel.{u}) (e u v a b f n : M.obj) :=
  (∃ z, M.atPair f n z ∧ ¬M.mem z n) ∧
  (∀ i j s t, M.mem i n → M.mem j n → M.atPair f i s → M.atPair f j t →
    (M.mem i j ↔ M.mem s t)) ∧
  (∀ i z, M.mem i n → M.mem z n → M.atPair f i z →
    M.mem z e ∧ (M.mem i a ↔ M.mem z u) ∧ (M.mem i b ↔ M.mem z v)) ∧
  ∀ z, M.mem z n → M.mem z e → ∃ i, M.mem i n ∧ M.atPair f i z

theorem stage_def (M : ZFCModel.{u}) (e u v a b f n : Nat) :
    M.D (fun s => Stage M (s e) (s u) (s v) (s a) (s b) (s f) (s n)) := by
  unfold Stage
  int16410

theorem lower (p : schedule M M.omega e f) (hn : M.mem n M.omega) :
    ¬M.mem (M.app f n) n := by
  obtain ⟨D,d⟩ := M.cut M.omega (M.env f)
    (fun s => ∃ z, M.atPair (s 1) (s 0) z ∧ M.mem z (s 0)) (by int16410)
  change ∀ i, M.mem i D ↔ M.mem i M.omega ∧ ∃ z, M.atPair f i z ∧ M.mem z i at d
  intro lt
  obtain ⟨i,hi,minimal⟩ := M.laws.foundation D
    (nonempty_set ((d _).mpr ⟨hn,_,(p.1.2 _ hn).2,lt⟩))
  obtain ⟨im,z,r,h⟩ := (d _).mp hi
  have mz := M.omega_ord.1 _ im _ h
  have q := (p.1.2 _ mz).2
  exact minimal z h ((d z).mpr ⟨mz,_,q,(p.2.2 _ _ _ _ q r).mp h⟩)

theorem stage_of (p : schedule M M.omega e f) (r : reads M M.omega f u a)
    (s : reads M M.omega f v b) (hn : M.mem n M.omega) : Stage M e u v a b f n := by
  refine ⟨⟨_,(p.1.2 _ hn).2,lower p hn⟩,fun i j x y _ _ => p.2.2 i j x y,
    fun i z _ _ k => ⟨(pair_domain p.1 k).2,r.2 i z k,s.2 i z k⟩,?_⟩
  intro z zn ze
  obtain ⟨i,h⟩ := p.2.1 z ze
  have mi := (pair_domain p.1 h).1
  have mz := M.omega_ord.1 _ hn _ zn
  refine ⟨i,?_,h⟩
  rcases M.omega_ord.2.2 _ _ mi mz with l|l|l
  · exact l.symm ▸ zn
  · exact M.omega_ord.2.1 _ hn _ zn _ l
  · exact (lower p mi (by rwa [map_at p.1 h])).elim

theorem common_stage {i j : M.obj} (mi : M.mem i M.omega) (mj : M.mem j M.omega) :
    ∃ n, M.mem n M.omega ∧ M.mem i n ∧ M.mem j n := by
  obtain ⟨n,mn,l,r⟩ := two_lengths (M.laws.infinity.1.2 _ mi) (M.laws.infinity.1.2 _ mj)
  exact ⟨n,mn,l _ ((M.mem_succ _ _).mpr (.inr rfl)),r _ ((M.mem_succ _ _).mpr (.inr rfl))⟩

theorem schedule_reads_iff (he : real M e) (_hu : real M u) (_hv : real M v)
    (ha : real M a) (hb : real M b) (m : M.Map f M.omega M.omega) :
    schedule M M.omega e f ∧ reads M M.omega f u a ∧ reads M M.omega f v b ↔
      ∀ n, M.mem n M.omega → Stage M e u v a b f n := by
  constructor
  · exact fun ⟨p,r,s⟩ _ hn => stage_of p r s hn
  intro h
  have bits {i z} (k : M.atPair f i z) :
      M.mem z e ∧ (M.mem i a ↔ M.mem z u) ∧ (M.mem i b ↔ M.mem z v) := by
    obtain ⟨mi,mz⟩ := pair_domain m k
    obtain ⟨n,mn,l,r⟩ := common_stage mi mz
    exact (h _ mn).2.2.1 i z l r k
  refine ⟨⟨⟨m.1,fun _ t => ⟨(bits (m.2 _ t).2).1,(m.2 _ t).2⟩⟩,?_,?_⟩,
    ⟨(M.laws.power_spec _ _).mp ha,fun _ _ k => (bits k).2.1⟩,
    (M.laws.power_spec _ _).mp hb,fun _ _ k => (bits k).2.2⟩
  · intro z ze
    have ms := M.laws.infinity.1.2 _ ((M.laws.power_spec _ _).mp he _ ze)
    obtain ⟨i,_,k⟩ := (h _ ms).2.2.2 z ((M.mem_succ _ _).mpr (.inr rfl)) ze
    exact ⟨i,k⟩
  · intro i j s t k w
    obtain ⟨n,mn,l,r⟩ := common_stage (pair_domain m k).1 (pair_domain m w).1
    exact (h _ mn).2.1 i j s t l r k w

end IU13B.ModelBT.Wadge.Projective

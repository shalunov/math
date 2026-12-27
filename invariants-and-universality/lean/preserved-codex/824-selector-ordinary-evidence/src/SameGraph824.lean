import Satisfaction824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
open IU16410
namespace Brief824.Approx
universe u v
variable {N : Sets.{u}} {M : Sets.{v}} (j : Inner N M)

def lift (D : System N) : System M :=
  ⟨j.i D.gates,j.i D.edges,j.i D.equal,j.i D.yes,j.i D.no⟩

theorem bounded (X : N.obj) (P : M.obj → Prop) (Q : N.obj → Prop)
    (e : ∀ i, P (j.i i) ↔ Q i) :
    (∀ i, M.mem i (j.i X) → P i) ↔ ∀ i, N.mem i X → Q i := by
  constructor
  · exact fun p i a => (e i).mp (p _ ((j.mem ..).mpr a))
  · intro q i a
    obtain ⟨k,h,rfl⟩ := j.unpack a
    exact (e k).mpr (q k h)

theorem lift_extend (D : System N) (W n v m u : N.obj) :
    extend (lift j D) (j.i W) (j.i n) (j.i v) (j.i m) (j.i u) ↔ extend D W n v m u := by
  unfold extend lift
  rw [j.mem]
  refine and_congr Iff.rfl (bounded j _ _ _ ?_)
  intro i
  simp only [j.at_pair,j.mem]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr (bounded j _ _ _ ?_) (imp_congr Iff.rfl (iff_congr Iff.rfl
      (bounded j _ _ _ ?_))))))
  · intro k
    rw [j.at_pair,j.at_pair]
  · intro k
    rw [j.at_pair,j.at_pair]

theorem lift_graph {D : System N} {W E : N.obj} (e : presents D W E) :
    presents (lift j D) (j.i W) (j.i E) := by
  intro n v m u x y ix iy
  obtain ⟨n',_,rfl⟩ := j.nat_back ix.1
  obtain ⟨v',_,rfl⟩ := j.nat_back ix.2.1
  obtain ⟨x',_,rfl⟩ := j.nat_back ix.2.2.1
  obtain ⟨m',_,rfl⟩ := j.nat_back iy.1
  obtain ⟨u',_,rfl⟩ := j.nat_back iy.2.1
  obtain ⟨y',_,rfl⟩ := j.nat_back iy.2.2.1
  rw [j.at_pair,lift_extend]
  exact e _ _ _ _ _ _ ((j.idx_iff ..).mp ix) ((j.idx_iff ..).mp iy)

def certificate (P : Prop) (p : N.obj) :=
  P → ∃ E G, records N p E ∧ records M (j.i p) (j.i E) ∧
    Rank.ranking N N.omega E G ∧ Rank.ranking M M.omega (j.i E) (j.i G)

/-- Produce one graph in the small model. Its projections represent
satisfiability separately in each universe, including new solutions. -/
theorem project_both (D : System N) :
    ∃ p, real N p ∧
      ((∃ x, Tree.projection N p x) ↔ ∃ V, sat D V) ∧
      ((∃ x, Tree.projection M (j.i p) x) ↔ ∃ V, sat (lift j D) V) ∧
      certificate j (¬ ∃ V, sat D V) p := by
  obtain ⟨W,w⟩ := dictionary j.inside
  obtain ⟨E,e⟩ := build j.inside D W
  obtain ⟨p,rp,r⟩ := j.inside.encode E
  have inside := projection j.inside w e rp r
  have outside := projection j.outside (upward j w) (lift_graph j e)
    ((j.real_iff p).mpr rp) (j.records_up rp r)
  exact ⟨p,rp,inside,outside,fun no => ((internal_transfer j).2.2.1 p rp).2
    (fun t => no (inside.mp t))⟩

theorem same (D : System N) : (∃ V, sat (lift j D) V) ↔ ∃ V, sat D V := by
  obtain ⟨p,rp,a,b,_⟩ := project_both j D
  rw [← a,← b]
  have e := ((internal_transfer j).2.2.1 _ rp).1
  exact ⟨fun u => Classical.byContradiction fun f => e.mpr f u,
    fun u => Classical.byContradiction fun f => e.mp f u⟩
end Brief824.Approx

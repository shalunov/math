import IU311InternalGlobalRosters
import IU4101AlignedCore

open IU16410 IU823FO IU311Internal IU4101AlignedCore Classical
noncomputable section
namespace IU4102ExtraGuard
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000

/-- An internal sequence of arbitrary dense-open banks on finite tuples
of Cantor reals. Each arity, including zero, has its own countable bank. -/
def TupleTests (M : Model.{u}) (T : M.obj) : Prop :=
  ∀ n : N M, Tests M n.v M.empty (read M T n.v)

def GuardedPool (M : Model.{u}) (T P : M.obj) : Prop :=
  ∀ (n : N M) (x : M.obj), On M n.v x → Injects M n.v x →
    (∀ i, M.mem i n.v → InPool M P (read M x i)) →
    Pass M (read M T n.v) x

def initial (n : N M) := IU311Internal.tab M n.v (fun i => i)

theorem initial_spec (n : N M) :
    FiniteRoster M n.v n (initial n) ∧ ∀ i, M.mem i n.v → read M (initial n) i = i := by
  have spec := tab_spec n.v (V.root M)
  refine ⟨⟨spec.1,fun i j hi hj eq => (spec.2 i hi).symm.trans (eq.trans (spec.2 j hj)),?_⟩,spec.2⟩
  intro x
  refine ⟨fun h => ⟨x,h,spec.2 _ h⟩,?_⟩
  rintro ⟨i,hi,rfl⟩
  exact (spec.2 _ hi).symm ▸ hi

def pulled (T : M.obj) (n j : N M) :=
  rosterPull M M.omega n.v n (initial n) (read M (read M T n.v) j.v)

theorem pulled_code (T : M.obj) {n j : Γ → N M} (hn : Num A n) (hj : Num A j) :
    V A (fun t => pulled T (n t) (j t)) :=
  vRosterPull hn.v hn (vTab hn.v (V.last A)) (((V.const T).rd hn.v).rd hj.v)

theorem pulled_tests {T : M.obj} (tests : TupleTests M T) (n j : N M) :
    OpenRel M M.omega M.empty (pulled T n j) ∧ DenseRel M M.omega M.empty (pulled T n j) :=
  ⟨rosterPull_open (small_nat n) (bounded_nat n) (initial_spec n).1 ((tests n).2 j).1,
   rosterPull_dense (bounded_nat n) (initial_spec n).1 ((tests n).2 j).2⟩

theorem pulled_hit {T x y : M.obj} {n j : N M}
    (hx : On M n.v x) (hy : ArrayOn M M.omega y)
    (pins : ∀ i, M.mem i n.v → read M y i = read M x i) (pass : M.mem y (pulled T n j)) :
    M.mem x (read M (read M T n.v) j.v) := by
  have eq : rosterEncode M n (initial n) (fixSlots M n.v y) = x := by
    apply On.ext (rosterEncode_spec _).1 hx
    intro i hi
    rw [read_roster_pull (initial_spec n).1 hi,(initial_spec n).2 i hi,pins i hi]
  exact eq ▸ (rosterPull_iff hy).mp pass

/-- Interleave the original board tests and all finite-tuple tests before
constructing the pool. Neither test family depends on the chosen pool. -/
theorem joint_tests {Q T : M.obj} (old : Tests M M.omega M.empty Q) (extra : TupleTests M T) :
    ∃ G, Tests M M.omega M.empty G ∧
      (∀ j : N M, read M G (cp 0 j).v = read M Q j.v) ∧
      ∀ n j : N M, read M G (cp 1 (cp n j)).v = pulled T n j := by
  let cell := fun k : N M => if lo k = 0 then read M Q (hi k).v
    else pulled T (lo (hi k)) (hi (hi k))
  let k := Num.norm (V.root M)
  have defn : V (base M) (fun x => cell (asN M x)) :=
    V.ite (k.lo.eq (Num.const 0)) ((V.const Q).rd k.hi.v) (pulled_code T k.hi.lo k.hi.hi)
  obtain ⟨G,g,read'⟩ := map_exists M.omega defn
  have at' (i : N M) : read M G i.v = cell i := by
    have r := read' _ i.ok
    rwa [asN_v] at r
  refine ⟨G,⟨g,?_⟩,?_,?_⟩
  · intro i
    rw [at']
    unfold cell
    split
    · exact old.2 _
    exact pulled_tests extra _ _
  · intro j
    rw [at']
    unfold cell
    rw [lo_cp,hi_cp,ite_eq_left rfl]
  intro n j
  rw [at']
  unfold cell
  rw [lo_cp,hi_cp,lo_cp,hi_cp,ite_eq_right nz]

theorem guarded_pool {Q T : M.obj} (old : Tests M M.omega M.empty Q) (extra : TupleTests M T) :
    ∃ P K, Raw M P K ∧ RawGoodSections M M.omega Q P ∧ GuardedPool M T P := by
  obtain ⟨G,tests,keep,added⟩ := joint_tests old extra
  obtain ⟨ι,_,hi⟩ := map_exists M.omega (V.root M)
  have id' (a : M.obj) (h : M.mem a M.omega) : read M ι a = a := hi a h
  obtain ⟨P,K,_,raw,sections⟩ := actual_raw_good_sections
    (fun j k jh kh eq => (id' j jh).symm.trans (eq.trans (id' k kh)))
    (fun j h => (id' j h).symm ▸ h) tests
  refine ⟨P,K,raw.raw,?_,?_⟩
  · intro a x sa ad xx vals inj j
    have h := sections a x sa ad xx vals inj (cp 0 j)
    rw [keep] at h
    exact h
  intro n x on inj pool j
  have xx : ArrayOn M n.v x := by
    refine ⟨on,?_⟩
    intro i hi
    obtain ⟨k,r,hr,e⟩ := pool _ hi
    exact e ▸ (raw.raw.runs k).2.2.1 _ hr
  obtain ⟨y,gy,read'⟩ := map_exists M.omega (V.const M.empty)
  have yy : ArrayOn M M.omega y := by
    refine ⟨gy,?_⟩
    intro i hi
    rw [read' i hi]
    exact (M.power_spec _ _).mpr (empty_sub _)
  obtain ⟨z,zz,pins,_,hit⟩ := extends_on_test sections (small_nat n) (bounded_nat n)
    xx pool inj yy (small_nat n) (bounded_nat n) 0 (cp 1 (cp n j))
    (fun _ _ _ k kh => (lt0 k kh).elim)
  rw [added] at hit
  exact pulled_hit on zz pins hit

theorem GuardedPool.aligned {P T : M.obj} (ok : GuardedPool M T P) :
    GuardedPool M T (IU4101LookupPoolAlignment.Aligned P) :=
  fun n x on inj pool => ok n x on inj (fun i hi => aligned_in_pool (pool i hi))

#print axioms guarded_pool
#print axioms GuardedPool.aligned
end IU4102ExtraGuard

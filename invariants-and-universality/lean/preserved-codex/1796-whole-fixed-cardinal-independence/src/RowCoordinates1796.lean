import UnmarkedSets1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {T U P W B n q r b D i : M.obj} {s : ScalarSystem M} {o : Curve s} {c : AxisField s}

variable {x : M.obj} {a : MagnitudeCut s} {v : Vec s W}

theorem marked_thin (l : Blocks M T U P W) (h : BlocksOf M T U W B)
    (hn : M.mem n M.omega) (u : M.atPair (M.app T n) r b) (bit : M.mem k (M.app U b))
    (p : Captures c x v) (e : VectorAt M c.group.id (positiveCode a) n k r x) : Thin B v := by
  intro D hd i j hi hj di dj ni nj
  obtain ⟨_,m,y,z,t,hm,q,ht,bad,d⟩ := (h _).mp hd
  obtain ⟨w,g,rfl⟩ := d i di
  obtain ⟨w',g',rfl⟩ := d j dj
  have row := ((l.ranks _ hm).2.1.row q).1.1
  have hw := (pair_domain row g.choose_spec).2
  have hw' := (pair_domain row g'.choose_spec).2
  obtain ⟨rfl,rfl,iw⟩ := e.support _ _ _ hm hw ht (fun s => ni ((p.zero hi).mpr s))
  have jw := (e.support _ _ _ hn hw' ht (fun s => nj ((p.zero hj).mpr s))).2.2
  rcases (l.ranks _ hn).2.1.2.2.1 _ _ _ _ _ _ u q iw g jw g' with rfl|⟨_,eq⟩
  · rfl
  exact (bad (eq ▸ bit)).elim

theorem unmarked_range (l : Blocks M T U P W) (h : BlocksOf M T U W B)
    (hn : M.mem n M.omega) (hk : M.mem k M.omega) (u : M.atPair (M.app T n) r b)
    (no : ¬M.mem k (M.app U b)) (g : SiteRow M W n r k q) :
    ∃ D, FiniteSet M D ∧ M.mem D B ∧ ∀ i, M.mem i D ↔ Passed M n q i := by
  obtain ⟨D,f,m⟩ := range_map g.1.1
  have mr := ((l.ranks _ hn).2.1.row u).1.1
  refine ⟨D,finite_le f (finite_nat hn),(h _).mpr ⟨?_,n,r,b,k,hn,u,hk,no,?_⟩,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := (m _).mp hi
    exact (g.1.1.2 _ hj).1
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := (m _).mp hi
    exact ⟨_,⟨_,(mr.2 _ hj).2⟩,g.2 _ hj⟩
  intro i
  rw [m]
  exact ⟨fun ⟨j,hj,e⟩ => ⟨j,hj,e ▸ (g.1.1.2 _ hj).2⟩,
    fun ⟨j,hj,e⟩ => ⟨j,hj,map_at g.1.1 e⟩⟩

theorem uniform_coordinates (l : Blocks M T U P W) (hn : M.mem n M.omega)
    (u : M.atPair (M.app T n) r b) (g : SiteRow M W n r k q)
    (p : Captures c x v) (e : VectorAt M c.group.id (positiveCode a) n k r x) :
    UniformRow v q n a := by
  intro i hi
  constructor
  · rintro ⟨j,hj,d⟩
    obtain rfl := map_at g.1.1 d
    apply MagnitudeCut.unique
    change M.app v.raw _ = a.obj
    rw [p.raw _ hi,g.2 _ hj,e.on _ hj]
    exact c.abs.2 _ _ _ (c.pos a) rfl
  intro no
  apply (p.zero hi).mpr
  apply byContradiction
  intro ne
  obtain ⟨m,z,hm,hz,rfl⟩ := (l.sites _).mp hi
  obtain ⟨w,t,hw,ht,rfl⟩ := (l.probes _).mp hz
  obtain ⟨rfl,rfl,j,jw⟩ := e.support _ _ _ hm hw ht ne
  have mr := ((l.ranks _ hn).2.1.row u).1.1
  have hj := (pair_domain mr jw).1
  have eq := g.2 _ hj
  rw [map_at mr jw] at eq
  unfold site at eq
  exact no ⟨_,hj,eq ▸ (g.1.1.2 _ hj).2⟩

end IU1796.Lower

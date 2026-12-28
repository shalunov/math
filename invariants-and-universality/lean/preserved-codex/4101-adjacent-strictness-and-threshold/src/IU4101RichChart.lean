import IU4101SyncCoupled
import IU4101ChartPairAbsoluteness
import IU4102PathParents
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Rich
open IU823FO IU4101ChartLift IU4101Chart IU4101LimitLocation
open IU4101InternalCollapse IU4102.Native IU4103
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4000000

/-- Interpret the two bits in the chart's address book at the very
same physical word bijections as the input. -/
structure Layout (A : WiringData M) (a W : M.obj) : Prop where
  H : IU4102.ZF M.obj
  hw : IU4102.omega M.omega
  ha : IU4102.ord a
  lad : IU4102.ladder M.omega a A.L
  space : SpacedLadders M.omega a A.L
  bank : PhysicalWordBijections M.omega a A.L W
  parent : ∀ i j r, i ∈ a → IU4102.succ j i → r ∈ i → ∀ k m : N M,
    Ancestry A i k r m ↔ PhysicalParent M.omega a A.L W i k.v r m.v
  branch : ∀ i p, i ∈ a → IU4102.lim i → maps p M.omega M.omega → ∀ n k : N M,
    Branch A i p n k ↔ PhysicalLocation M.omega A.L W i p n.v (rung A.L i n) k.v

structure Realized (A : WiringData M) (a W I F U D : M.obj) : Prop where
  ordI : IU4102.ord I
  bound : IU4102.sub I a
  fg : IU4102.fam F (IU4102.el I)
  streams : ∀ i f, IU4102.val F i f → ∃ K, maps f M.omega K
  tab : PhysicalTable M.omega a A.L W I F U
  typedU : ∀ i u, IU4102.val U i u → ∃ K, maps u M.omega K
  paths : ∀ i u k b, IU4102.val U i u → IU4102.lim i → IU4102.val u k b →
    IU4102.fam b (IU4102.el M.omega)
  raw : RawAddressData M.omega a D
  rows : ∀ i R, i ∈ I → (IU4102.val D i R ↔ SyncRow M.omega A.L F U i R)

variable {A : WiringData M} {a W I F U D i j : M.obj}

theorem realized {g B Slots C T X : M.obj}
    (ordI : IU4102.ord I) (ia : IU4102.sub I a)
    (bs : RichBanks M.omega I A.L B)
    (r : IU4101Sync.Run M.omega a I A.L W B Slots C T X g F U D) :
    Realized A a W I F U D := by
  refine ⟨ordI,ia,r.bank.1,?_,r.physical,?_,?_,r.raw,r.rows⟩
  · intro i f fi
    obtain ⟨K,_,fm⟩ := r.bank.maps_row fi
    exact ⟨K,fm⟩
  · intro i u ui
    obtain ⟨K,_,um⟩ := r.physical.maps_row r.bank ui
    exact ⟨K,um⟩
  · intro i u k b ui li kb
    obtain ⟨K,ik,um⟩ := r.physical.maps_row r.bank ui
    exact (bs.paths i K ik li b (typed um kb).2).1

theorem Realized.label (X : Realized A a W I F U D) (ii : i ∈ I) (k : N M) :
    IU4102.val (read M U i) k.v (rawPath i U k) := by
  obtain ⟨K,m⟩ := X.typedU i _ (legal_read_old X.tab.1 ii)
  exact legal_read_old m k.ok

theorem Realized.read_label (X : Realized A a W I F U D) {u x : M.obj}
    (k : N M) (iu : IU4102.val U i u) (kx : IU4102.val u k.v x) :
    rawPath i U k = x := by
  obtain ⟨_,um⟩ := X.typedU i u iu
  unfold rawPath
  rw [read_old X.tab.1 iu]
  exact read_old um kx

theorem Realized.row (X : Realized A a W I F U D) (ii : i ∈ I) :
    (IU4102.void i ∧ BaseVirtual M.omega (read M U i) (read M D i)) ∨
    (∃ j g, IU4102.succ j i ∧ IU4102.val U j g ∧
      MaskVirtual M.omega (read M U i) g (read M D i)) ∨
    (IU4102.lim i ∧ RungRoster M.omega A.L F i (read M U i) (read M D i)) := by
  obtain ⟨u,iu,rs⟩ := (X.rows i _ ii).mp (legal_read_old X.raw.family (X.bound i ii))
  rw [read_old X.tab.1 iu]
  exact rs

theorem Realized.base (X : Realized A a W I F U D) (ii : i ∈ I)
    (z : IU4102.void i) (k : N M) :
    IU4102.graph (rawPath i D k) (IU4102.el M.omega) Bits ∧
      SupportBits M.omega (rawPath i D k) (rawPath i U k) := by
  rcases X.row ii with ⟨_,b⟩|⟨j,_,sj,_⟩|⟨li,_⟩
  · obtain ⟨_,_,kx,g,s⟩ := (b.2 k.v _).mp (legal_read_old b.1 k.ok)
    exact ⟨g,(X.read_label k (legal_read_old X.tab.1 ii) kx).symm ▸ s⟩
  · exact (z j (succMem sj)).elim
  · exact (li.1 z).elim

theorem Realized.mask (X : Realized A a W I F U D) (H : IU4102.ZF M.obj)
    (ii : i ∈ I) (sj : IU4102.succ j i) (k n : N M) :
    n.v ∈ rawPath i D k ↔ rawPath j U n ∈ rawPath i U k := by
  rcases X.row ii with ⟨z,_⟩|⟨j',g,sj',jg,b⟩|⟨li,_⟩
  · exact (z j (succMem sj)).elim
  · have e := predEq H sj' sj
    subst j'
    have ji := X.ordI.1 i ii j (succMem sj)
    obtain ⟨_,S,ks,m⟩ := (b.2 k.v _).mp (legal_read_old b.1 k.ok)
    have eq := X.read_label k (legal_read_old X.tab.1 ii) ks
    rw [eq]
    refine (m n.v).trans ⟨?_,?_⟩
    · rintro ⟨_,x,nx,xs⟩
      exact (X.read_label n jg nx).symm ▸ xs
    · intro xs
      exact ⟨n.ok,_,(read_old X.tab.1 jg) ▸ X.label ji n,xs⟩
  · exact (li.2 ⟨j,sj⟩).elim

theorem Realized.path (X : Realized A a W I F U D)
    (ii : i ∈ I) (li : IU4102.lim i) (k : N M) :
    IU4102.fam (rawPath i U k) (IU4102.el M.omega) ∧
      RungPath M.omega A.L F i (rawPath i U k) (rawPath i D k) := by
  rcases X.row ii with ⟨z,_⟩|⟨j,_,sj,_⟩|⟨_,r⟩
  · exact (li.1 z).elim
  · exact (li.2 ⟨j,sj⟩).elim
  obtain ⟨_,b,kb,rp⟩ := (r.2 k.v _).mp (legal_read_old r.1 k.ok)
  exact ⟨X.paths i _ _ _ (legal_read_old X.tab.1 ii) li (X.label ii k),
    (X.read_label k (legal_read_old X.tab.1 ii) kb).symm ▸ rp⟩

end IU4101Rich

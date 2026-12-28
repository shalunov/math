import RelayFiniteFactorExtensionalNative
import FragInjective

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

/-- Identify the actual set obtained by restricting and evaluating the
internally coded multi-seed stock, with exactly the represented finite
support values. No arbitrary factor hull or omitted subsets. -/
theorem actual_cutoff_range_exact
    {V : ZFCModel.{0}} {X Y j G ell A C K R R' Q U : V.obj}
    (e : Elementary V X Y j) (ty : V.isTrans Y)
    (gm : ∃ W, V.Map G V.omega W)
    (range : ∀ n, V.mem n V.omega → V.mem (V.app G n) C)
    (inside : ∀ n, V.mem n V.omega → V.mem (V.app G n) X)
    (k : V.Map K C (V.power X))
    (stock : ∀ D, V.mem D C → ∀ f, V.mem f (V.app K D) ↔ V.mem f X ∧ V.Map f D A)
    (allSeeds : ∀ n z, V.mem n V.omega → V.Map z n ell → V.mem z (V.app j (V.app G n)))
    (bound : ∀ n, V.mem n V.omega → ∀ f, V.Map f (V.app G n) A → V.mem f X)
    (r : ∀ t, V.mem t R ↔ FactorRepresentative V C Y j K t)
    (rr : ∀ t, V.mem t R' ↔ V.mem t R ∧ CutoffRepresentative V G ell t)
    (u : ∀ x, V.mem x U ↔ ∃ t, V.mem t R' ∧ V.atPair Q t x)
    (eqv : ∀ t x, V.mem t R' → (V.atPair Q t x ↔ multiSeedValue V j t x)) :
    ∀ x, V.mem x U ↔ FiniteFactorValue V j G ell A x := by
  obtain ⟨W,m⟩ := gm
  intro x
  constructor
  · intro xu
    obtain ⟨t,tr,q⟩ := (u _).mp xu
    obtain ⟨br,n,D,z,f,b,dg,zm,eb,et⟩ := (rr _).mp tr
    obtain ⟨D',z',f',S,dC,_,_,ks,fs,eq⟩ := (r _).mp br
    subst b
    obtain ⟨lft,fe⟩ := ordered_inj (M := V) (et.symm.trans eq)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) lft
    subst f'
    have nn := (pair_domain m dg).1
    have Deq := map_at m dg
    obtain ⟨fx,fm⟩ := (stock _ dC f).mp (map_at k ks ▸ fs)
    obtain ⟨D',z',f',b,t',rfl,ev,jf,zx⟩ := (eqv _ _ tr).mp q
    obtain ⟨lft,fe⟩ := ordered_inj (M := V) (et.symm.trans ev)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) lft
    subst f'
    exact ⟨n,z,f,nn,supportMap_iff.mp zm,Deq ▸ fm,(map_at e.1 jf).symm ▸ zx⟩
  · rintro ⟨n,z,f,nn,zm,fm,zx⟩
    let D := V.app G n
    let t := V.ordered (V.ordered D z) f
    have zj := allSeeds _ _ nn zm
    have zY := ty _ (e.1.2 _ (inside _ nn)).1 _ zj
    have dc := range _ nn
    have fx := bound _ nn _ fm
    have ks := (k.2 _ dc).2
    have fs := (stock _ dc _).mpr ⟨fx,fm⟩
    have rt : V.mem t R := (r _).mpr ⟨D,z,f,_,dc,zY,zj,ks,fs,rfl⟩
    have rt' : V.mem t R' := (rr _).mpr ⟨rt,n,D,z,f,_,(m.2 _ nn).2,
       supportMap_iff.mpr zm,rfl,rfl⟩
    exact (u _).mpr ⟨t,rt',(eqv _ _ rt').mpr ⟨D,z,f,_,_,rfl,rfl,(e.1.2 _ fx).2,zx⟩⟩

/-- Actual Mostowski realization of the finite factor image in the same
membership model. The available internal recursion is FragGraph; the
extensionality supplied by finite_factor_extensional gives injectivity. -/
theorem collapse_extensional_factor_image {V : ZFCModel.{0}} {U : V.obj}
    (sep : ∀ u v, V.mem u U → V.mem v U → u ≠ v →
      ∃ w, V.mem w U ∧ Separates V w u v) :
    ∃ T c, V.Map c U T ∧ V.Onto c U T ∧ V.InjOn c U ∧ V.isTrans T ∧
      ∀ x y, V.mem x U → V.mem y U → (V.mem (V.app c x) (V.app c y) ↔ V.mem x y) := by
  open IU13B2.Dyadic.Fragment in
  obtain ⟨B,T,c,g⟩ := graph V U
  have eq := g.total
  subst B
  have ext : IU13B2.Dyadic.Fragment.Ext V U := by
    intro x y xu yu agree
    by_contra ne
    obtain ⟨z,zu,s⟩ := sep _ _ xu yu ne
    exact s.elim (fun p => p.2 ((agree _ zu).mp p.1)) (fun p => p.2 ((agree _ zu).mpr p.1))
  have inj := g.injective ext
  obtain ⟨m,onto⟩ := g.maps
  refine ⟨T,c,m,onto,inj,?_,?_⟩
  · intro t tA z zt
    obtain ⟨x,xU,rfl⟩ := onto _ tA
    obtain ⟨y,yU,_,rfl⟩ := (g.image xU).mp zt
    exact (m.2 _ yU).1
  · intro x y xU yU
    constructor
    · intro xy
      obtain ⟨a,aU,ay,eq⟩ := (g.image yU).mp xy
      exact inj _ _ aU xU eq ▸ ay
    · intro xy
      exact (g.image yU).mpr ⟨x,xU,xy,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom

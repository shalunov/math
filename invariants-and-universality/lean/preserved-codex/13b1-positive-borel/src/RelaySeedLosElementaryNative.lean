import RelaySeedLosAlgebraNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def SeedConstant (M : ZFCModel.{0}) (D A f a : M.obj) :=
  LevyGraph M f D A ∧ ∀ d, M.mem d D → M.atPair f d a

theorem intrinsic_seed_constant_map {D A a : M.obj} (aa : M.mem a A) :
    ∃ f, SeedConstant M D A f a := by
  obtain ⟨f,r⟩ := M.relate D A (M.env a) (fun p => p 1 = p 2) (by sets16410)
  change M.Rel D A f (fun _ b => b = a) at r
  obtain ⟨m,proof⟩ := r.map (fun _ _ => ⟨a,aa,rfl,fun _ _ p => p⟩)
  exact ⟨f,LevyGraph.of_map m,fun d dd => (r.2 _ _ dd aa).mpr rfl⟩

theorem seed_constant_unique {D A f g a : M.obj}
    (h : SeedConstant M D A f a) (k : SeedConstant M D A g a) : f = g := by
  exact M.laws.ext _ _ (fun z => by
    constructor
    · intro zz
      obtain ⟨d,dd,rfl⟩ := h.1.map.1 _ zz
      exact (map_at h.1.map (h.2 _ dd)).symm ▸ k.2 _ dd
    · intro zz
      obtain ⟨d,dd,rfl⟩ := k.1.map.1 _ zz
      exact (map_at k.1.map (k.2 _ dd)).symm ▸ h.2 _ dd)

theorem intrinsic_seed_diagonal_elementary {D F A T H q : M.obj}
    (uf : SeedUltra M D F) (a0 : ∃ a, M.mem a A)
    (stock : ∀ f, M.mem f H ↔ M.Map f D A)
    (qm : M.Map q H T) (qo : M.Onto q H T)
    (atomic : ∀ f g c, M.mem f H → M.mem g H →
      (testAt M c (M.app q f) (M.app q g) ↔ modSeed M D F f g c)) :
    ∃ j, Elementary M A T j ∧
      ∀ f a, M.mem a A → SeedConstant M D A f a → M.app j a = M.app q f := by
  obtain ⟨j,jr⟩ := M.relate A T (push D (push A (M.env q)))
    (fun p => ∃ f, SeedConstant M (p 2) (p 3) f (p 0) ∧ M.atPair (p 4) f (p 1))
    (by unfold SeedConstant LevyGraph; sets16410)
  change M.Rel A T j (fun a y => ∃ f, SeedConstant M D A f a ∧ M.atPair q f y) at jr
  obtain ⟨jm,js⟩ := jr.map (by
    intro a aa
    obtain ⟨f,cf⟩ := intrinsic_seed_constant_map (D := D) aa
    have fh := (stock _).mpr cf.1.map
    refine ⟨_,(qm.2 _ fh).1,⟨_,cf,(qm.2 _ fh).2⟩,?_⟩
    rintro y _ ⟨g,cg,gy⟩
    obtain rfl := seed_constant_unique cg cf
    exact (map_at qm gy).symm)
  have val f a (aa : M.mem a A) (cf : SeedConstant M D A f a) : M.app j a = M.app q f := by
    obtain ⟨g,cg,gx⟩ := js _ aa
    obtain rfl := seed_constant_unique cg cf
    exact (map_at qm gx).symm
  have ji : M.InjOn j A := by
    intro a b aa ba eq
    obtain ⟨f,cf⟩ := intrinsic_seed_constant_map (D := D) aa
    obtain ⟨g,cg⟩ := intrinsic_seed_constant_map (D := D) ba
    rw [val _ _ aa cf,val _ _ ba cg] at eq
    have fh := (stock _).mpr cf.1.map
    have gh := (stock _).mpr cg.1.map
    obtain ⟨C,cc,rr⟩ := (atomic _ _ true fh gh).mp eq
    have nonempty : ∃ d, M.mem d C := by
      by_contra zero
      have z : C = M.empty := M.laws.ext _ _ (fun x => ⟨fun h => (zero ⟨x,h⟩).elim,
        fun h => (M.laws.empty_spec _ h).elim⟩)
      exact uf.toSeedFilter.proper (z ▸ cc)
    obtain ⟨d,dc⟩ := nonempty
    obtain ⟨dd,p⟩ := (rr _).mp dc
    change M.app f d = M.app g d at p
    rwa [map_at cf.1.map (cf.2 _ dd),map_at cg.1.map (cg.2 _ dd)] at p
  refine ⟨j,⟨jm,ji,?_⟩,val⟩
  intro n nw X Y ca ct a b paired s t ss tt st
  have sm := (ca _).mp ss
  have tm := (ct _).mp tt
  obtain ⟨G,g,los⟩ := intrinsic_seed_los_all_relations uf a0 stock ca ct qm qo atomic
  have los' := los _ _ (paired _ g)
  obtain ⟨S,sr⟩ := M.relate n H (push s (push D (M.env A)))
    (fun p => ∃ a, M.atPair (p 2) (p 0) a ∧ SeedConstant M (p 3) (p 4) (p 1) a)
    (by unfold SeedConstant LevyGraph; sets16410)
  change M.Rel n H S (fun i f => ∃ a, M.atPair s i a ∧ SeedConstant M D A f a) at sr
  obtain ⟨SM,sc⟩ := sr.map (by
    intro i ii
    obtain ⟨f,cf⟩ := intrinsic_seed_constant_map (D := D) (sm.2 _ ii).1
    refine ⟨f,(stock _).mpr cf.1.map,⟨_,(sm.2 _ ii).2,cf⟩,?_⟩
    rintro g _ ⟨a,sa,cg⟩
    rw [← map_at sm sa] at cg
    exact seed_constant_unique cg cf)
  obtain ⟨W,wm,w⟩ := intrinsic_seed_transpose_tuple SM (fun f h => (stock f).mp h) ca
  have matched i (ii : M.mem i n) : M.app t i = M.app q (M.app S i) := by
    obtain ⟨a,sa,cf⟩ := sc _ ii
    rw [st _ ii,map_at sm sa,val _ _ (pair_domain sm sa).2 cf]
  have fixed d (dd : M.mem d D) : M.app W d = s := by
    have wm' := (ca _).mp (wm.2 _ dd).1
    have rd := seed_tuple_read_at SM (fun f h => (stock f).mp h) wm' (w _ dd) dd
    have v i (ii : M.mem i n) : M.app (M.app W d) i = M.app s i := by
      obtain ⟨a,sa,cf⟩ := sc _ ii
      rw [rd _ ii,map_at cf.1.map (cf.2 _ dd),map_at sm sa]
    exact M.laws.ext _ _ (fun z => by
      constructor
      · intro h
        obtain ⟨i,ii,rfl⟩ := wm'.1 _ h
        exact (v _ ii).symm ▸ (sm.2 _ ii).2
      · intro h
        obtain ⟨i,ii,rfl⟩ := sm.1 _ h
        exact (v _ ii) ▸ (wm'.2 _ ii).2)
  have same : SeedAccepted M D F (fun d => M.mem (M.app W d) a) ↔ M.mem s a := by
    constructor
    · rintro ⟨C,cc,c⟩
      by_contra no
      have e : C = M.empty := M.laws.ext _ _ (fun d => ⟨fun h => by
        obtain ⟨dd,ha⟩ := (c _).mp h
        exact (no (fixed _ dd ▸ ha)).elim,
        fun h => (M.laws.empty_spec _ h).elim⟩)
      exact uf.toSeedFilter.proper (e ▸ cc)
    · intro yes
      exact ⟨D,uf.toSeedFilter.whole,fun d => ⟨fun dd => ⟨dd,Eq.mp (congrArg (fun z => M.mem z a) (fixed _ dd).symm) yes⟩,And.left⟩⟩
  exact ((los' _ _ _ SM wm tm matched w).trans same).symm

end IU13B2.Dyadic.InternalTree.Loom

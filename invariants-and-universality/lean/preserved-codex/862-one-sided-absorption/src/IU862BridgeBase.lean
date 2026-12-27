import IU861NativePrinted
import IU822FairWhole

open IU16410 IU823FO IU882
noncomputable section
namespace IU862.Native.Bridge
universe u
open IU822Internal
variable {M : Model.{u}}

instance nativeStructure (M : Model.{u}) : L.Structure M.obj where
  funMap := fun x => nomatch x
  RelMap := fun {_} h v => M.mem (v ⟨0, by rw [h.down]; decide⟩) (v ⟨1, by rw [h.down]; decide⟩)

theorem mem_iff {x y : M.obj} : mem x y ↔ M.mem x y := Iff.rfl

theorem zero_iff {x : M.obj} : zero x ↔ x = M.empty := by
  constructor
  · intro h
    exact M.ext _ _ fun y => iff_of_false (h y) (M.empty_spec _)
  · rintro rfl
    exact M.empty_spec

theorem succ_iff {x y : M.obj} : succ x y ↔ y = M.succ x := by
  have sp (z : M.obj) : M.mem z (M.succ x) ↔ M.mem z x ∨ z = x := by
    simp only [Sets.succ, Sets.singleton, M.union_spec, M.pair_spec]
    constructor
    · rintro ⟨b,rfl|rfl,h⟩
      · exact Or.inl h
      · exact Or.inr (((M.pair_spec _ _ _).mp h).elim id id)
    · rintro (h|rfl)
      · exact ⟨_,Or.inl rfl,h⟩
      · exact ⟨_,Or.inr rfl,(M.pair_spec _ _ _).mpr (.inl rfl)⟩
  exact ⟨fun h => M.ext _ _ fun z => (h z).trans (sp z).symm,fun e => e.symm ▸ sp⟩

theorem ind_iff {A : M.obj} : inductiveSet A ↔ M.inductiveSet A := by
  constructor
  · rintro ⟨⟨e,h,he⟩,s⟩
    obtain rfl := zero_iff.mp h
    refine ⟨he,fun x hx => ?_⟩
    obtain ⟨y,hy,hy'⟩ := s x hx
    exact succ_iff.mp hy ▸ hy'
  · intro h
    exact ⟨⟨_,zero_iff.mpr rfl,h.1⟩,fun x hx => ⟨_,succ_iff.mpr rfl,h.2 x hx⟩⟩

theorem native_omega (M : Model.{u}) : omega M.omega :=
  ⟨ind_iff.mpr M.infinity.1,fun x hx => M.infinity.2 x (ind_iff.mp hx)⟩

theorem omega_iff {x : M.obj} : omega x ↔ x = M.omega := by
  exact ⟨fun h => M.ext _ _ fun i =>
    ⟨h.2 _ (native_omega M).1 i, (native_omega M).2 _ h.1 i⟩,fun e => e.symm ▸ native_omega M⟩

theorem nat_iff {x : M.obj} : nat x ↔ M.mem x M.omega := by
  constructor
  · rintro ⟨w,hw,hx⟩
    obtain rfl := omega_iff.mp hw
    exact hx
  · exact fun hx => ⟨_,native_omega M,hx⟩

theorem pair_iff {p x y : M.obj} : pairSet p x y ↔ p = M.pair x y :=
  ⟨fun h => M.ext _ _ fun z => (h z).trans (M.pair_spec _ _ z).symm,
    fun e => e.symm ▸ M.pair_spec x y⟩

theorem ordered_iff {p x y : M.obj} : orderedPair p x y ↔ p = M.ordered x y := by
  constructor
  · rintro ⟨s,t,hs,ht,hp⟩
    rw [pair_iff.mp hp,pair_iff.mp hs,pair_iff.mp ht]
    rfl
  · rintro rfl
    exact ⟨_,_,pair_iff.mpr rfl,pair_iff.mpr rfl,pair_iff.mpr rfl⟩

theorem app_iff {f x y : M.obj} : app f x y ↔ M.mem (M.ordered x y) f := by
  simp only [app,ordered_iff,exists_eq_left,mem_iff]

theorem app_read {f X Y : M.obj} (g : Maps M X Y f) {x y : M.obj} :
    app f x y ↔ M.mem x X ∧ y = IU823FO.read M f x := by
  rw [app_iff,g.1]
  constructor
  · rintro ⟨z,hz,e⟩
    obtain ⟨rfl,rfl⟩ := op_inj e
    exact ⟨hz,rfl⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨_,hx,rfl⟩

theorem graph_iff {f a b : M.obj} : graph f a b ↔ Maps M a b f := by
  constructor
  · intro g
    have read_eq {x y : M.obj} (h : app f x y) : IU823FO.read M f x = y := by
      apply pick_spec (p := M.atPair f x) (app_iff.mp h)
      exact fun _ he => app_unique g (app_iff.mpr he) h
    constructor
    · intro z
      constructor
      · intro hz
        obtain ⟨x,y,hx,_,h⟩ := g.1 _ hz
        have e := ordered_iff.mp h
        subst z
        exact ⟨x,hx,by rw [read_eq (app_iff.mpr hz)]⟩
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨y,hy,_⟩ := g.2 _ hx
        rw [read_eq hy]
        exact app_iff.mp hy
    · intro x hx
      obtain ⟨y,hy,_⟩ := g.2 x hx
      rw [read_eq hy]
      obtain ⟨w,v,_,hv,h⟩ := g.1 _ (app_iff.mp hy)
      obtain ⟨_,rfl⟩ := op_inj (ordered_iff.mp h)
      exact hv
  · intro g
    constructor
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := (g.1 _).mp hz
      exact ⟨_,_,hx,g.2 _ hx,ordered_iff.mpr rfl⟩
    · intro x hx
      exact ⟨_,(app_read g).mpr ⟨hx,rfl⟩,fun _ h => ((app_read g).mp h).2⟩

end IU862.Native.Bridge
end

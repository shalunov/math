import IU11121Model
/-! A native random extension from any ground fair product. The event
of full measure itself supplies a valid starting condition. -/
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {R : Forcing.Order V.toSets}

theorem unit_times {n : V.obj} (hn : V.mem n V.omega) :
    NatMul V.toSets V.one n n := by
  have zero := (V.mem_succ V.empty V.empty).mpr (.inr rfl)
  obtain ⟨p,hp⟩ := V.cartesian V.one n
  obtain ⟨f,hf⟩ := V.relate p n (V.env V.empty)
    (fun s => s 0 = V.ordered (s 2) (s 1)) (D.orderedEq V 0 5 1)
  obtain ⟨m,ev⟩ := hf.map (by
    intro t ht
    obtain ⟨x,y,hx,hy,e⟩ := (hp t).mp ht
    have xz := ((V.mem_succ _ _).mp hx).resolve_left (V.laws.empty_spec x)
    rw [xz] at e
    exact ⟨y,hy,e,fun z _ h => (ordered_inj (M := V) (h.symm.trans e)).2⟩)
  have get (t) (ht : V.mem t p) : t = V.ordered V.empty (V.app f t) := ev t ht
  refine ⟨hn,p,hp,f,m,fun a b ha hb e => (get a ha).trans
    ((congrArg (V.ordered V.empty) e).trans (get b hb).symm),?_⟩
  intro y hy
  have h := (hp (V.ordered V.empty y)).mpr ⟨_,_,zero,hy,rfl⟩
  exact ⟨_,h,(ordered_inj (M := V) (get _ h).symm).2⟩

theorem full_positive {x b ν : V.obj} (pr : Probability V.toSets x b ν) :
    Positive V.toSets b ν x := by
  have h1 : V.mem V.one V.omega := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  have h2 : V.mem V.two V.omega := V.laws.infinity.1.2 _ h1
  have m1 : V.mem V.empty V.one := (V.mem_succ _ _).mpr (.inr rfl)
  have m2 : V.mem V.one V.two := (V.mem_succ _ _).mpr (.inr rfl)
  have n1 : V.one ≠ V.empty := fun e => V.laws.empty_spec _ (e ▸ m1)
  have n2 : V.two ≠ V.empty := fun e => V.laws.empty_spec _ (e ▸ m2)
  have r : Ratio V.toSets (V.ordered V.one V.two) V.one V.two := ⟨h1,h2,n2,rfl⟩
  have u : Ratio V.toSets (V.ordered V.one V.one) V.one V.one := ⟨h1,h1,n1,rfl⟩
  have pos := (pr.2.2.2.2.1 (V.ordered V.one V.two)).mpr
    ⟨⟨_,_,r,n1⟩,_,_,_,_,_,_,r,u,unit_times (V := V) h1,unit_times (V := V) h2,m2⟩
  exact ⟨pr.1.2.1,fun e => V.laws.empty_spec _ (e ▸ pos)⟩

variable {k j x b ν p : V.obj} (fair : FairProduct V.toSets k j x b ν)
  (A : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
  (g : Generic (randomOrder V.laws fair.2.2.2.1) G)

noncomputable def randomOver : RandomOver V (extension A g) k := by
  have h := random_filter V.laws fair.2.2.2.1 g
  refine ⟨j,x,b,ν,fair,check A g,fun _ _ e => check_injective A g e,old_members A g,
    filterObj A g,?_,?_,?_,?_,?_,generated A g⟩
  · obtain ⟨t,ht⟩ := h.1
    exact ⟨t,(in_filter A g t).mpr ht⟩
  · intro z hz
    obtain ⟨t,ht,e⟩ := (filter_mem A g z).mp hz
    exact ⟨t,h.2.1 t ht,e⟩
  · intro u v hu hv le
    exact (in_filter A g _).mpr (h.2.2.1 u ((in_filter A g _).mp hu) v hv le)
  · intro u v hu hv
    obtain ⟨r,hr,ru,rv⟩ := h.2.2.2.1 u ((in_filter A g _).mp hu) v ((in_filter A g _).mp hv)
    exact ⟨r,(in_filter A g _).mpr hr,ru,rv⟩
  · intro d hd
    obtain ⟨t,ht,td⟩ := h.2.2.2.2 d hd
    exact ⟨t,td,(in_filter A g _).mpr ht⟩

include fair in
theorem random_below [Countable V.obj] (hp : Positive V.toSets b ν p) :
    ∃ B : ZFCModel.{0}, Countable B.obj ∧
      ∃ F : RandomOver V B k, F.bits = j ∧ F.space = x ∧ F.events = b ∧ F.ν = ν ∧
        B.mem (F.old p) F.G := by
  obtain ⟨code⟩ := random_code (V := V) fair.2.2.2.1
  obtain ⟨U,h,m⟩ := generate (randomOrder V.laws fair.2.2.2.1) hp
  exact ⟨_,extension_countable code h,randomOver fair code h,rfl,rfl,rfl,rfl,
    (in_filter code h _).mpr m⟩

include fair in
theorem random_exists [Countable V.obj] :
    ∃ B : ZFCModel.{0}, Countable B.obj ∧ Nonempty (RandomOver V B k) := by
  obtain ⟨B,hB,F,_⟩ := random_below fair (full_positive (V := V) fair.2.2.2.1)
  exact ⟨B,hB,⟨F⟩⟩

end IU11121.Extension

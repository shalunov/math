import IU13BRankBound

/-! Printed principle I, with the domain, arbitrary function, continuous
map, set of coincidences and both cardinal comparisons internal to M.
The image of the first-coordinate table has size exactly aleph-one once
its fibers are countable. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
variable {r : M.obj}

def Agreement (M : ZFCModel.{u}) (X r : M.obj) :=
  ∀ D, M.sub D X → M.Equinum D M.omegaOne → ∀ f, M.Map f D X →
    ∃ g Y, Continuous M X r g ∧
      (∀ x, M.mem x Y ↔ M.mem x D ∧ M.app g x = M.app f x) ∧ ¬ M.AtMost Y M.omega

def fibers (M : ZFCModel.{u}) (X f : M.obj) :=
  ∀ x, M.mem x X → ∀ A, M.sub A M.omegaOne →
    (∀ α, M.mem α A → M.app f α = x) → M.AtMost A M.omega

def thin (M : ZFCModel.{u}) (X r f g : M.obj) :=
  ∀ v, Continuous M X r v → ∀ A, M.sub A M.omegaOne →
    (∀ α, M.mem α A → M.app g α = M.app v (M.app f α)) → M.AtMost A M.omega

theorem range_size (m : M.Map f M.omegaOne X) (k : fibers M X f) :
    ∃ D j, M.sub D X ∧ M.Equinum D M.omegaOne ∧ M.Map j D M.omegaOne ∧
      M.InjOn j D ∧ ∀ x, M.mem x D → M.app f (M.app j x) = x := by
  obtain ⟨D,q⟩ := M.cut X (M.env f) (fun a => ∃ α, M.atPair (a 1) α (a 0)) (by int16410)
  change ∀ x, M.mem x D ↔ M.mem x X ∧ ∃ α, M.atPair f α x at q
  have sub : M.sub D X := fun _ h => ((q _).mp h).1
  obtain ⟨R,p⟩ := M.relate D M.omegaOne (M.env f)
    (fun s => M.atPair (s 2) (s 1) (s 0)) (by int16410)
  change M.Rel D M.omegaOne R (fun x α => M.atPair f α x) at p
  obtain ⟨j,u,v⟩ := select p (fun x h => by
    obtain ⟨_,α,g⟩ := (q x).mp h
    exact ⟨_,(pair_domain m g).1,g⟩)
  have e (x) (hx : M.mem x D) := map_at m (v x hx)
  have inj : M.InjOn j D := by
    intro x y a b h
    rw [← e _ a,← e _ b,h]
  refine ⟨D,j,sub,antisymm ⟨j,u,inj⟩ ?_,u,inj,e⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨a,_,ha,l⟩ := below_cardinal (first M).1 no
  apply uncountable M
  apply cover_bound (r := R) ⟨M.omega_card,.inl rfl⟩ (trans l (below_one ha))
  · intro α hα
    obtain ⟨y,z⟩ := m.2 _ hα
    have d := (q _).mpr ⟨y,_,z⟩
    exact ⟨_,d,(p.2 _ _ d hα).mpr z⟩
  · intro x hx U t
    apply k x (sub _ hx) U (fun _ a => ((t _).mp a).1)
    intro α hα
    obtain ⟨o,l⟩ := (t _).mp hα
    exact map_at m ((p.2 _ _ hx o).mp l)

theorem compose_map (a : M.Map f X Y) (b : M.Map g Y Z) :
    ∃ h, M.Map h X Z ∧ ∀ x, M.mem x X → M.app h x = M.app g (M.app f x) := by
  obtain ⟨R,t⟩ := M.relate X Z (push f (M.env g))
    (fun s => ∃ y, M.atPair (s 2) (s 0) y ∧ M.atPair (s 3) y (s 1)) (by int16410)
  change M.Rel X Z R (fun x z => ∃ y, M.atPair f x y ∧ M.atPair g y z) at t
  obtain ⟨h,m,k⟩ := select t (fun x hx => ⟨_,(b.2 _ (a.2 _ hx).1).1,
    _,(a.2 _ hx).2,(b.2 _ (a.2 _ hx).1).2⟩)
  refine ⟨h,m,?_⟩
  intro x hx
  obtain ⟨_,u,v⟩ := k _ hx
  rw [map_at a u,map_at b v]

theorem no_thin (l : Agreement M X r) (m : M.Map f M.omegaOne X)
    (n : M.Map g M.omegaOne X) (k : fibers M X f) (t : thin M X r f g) : False := by
  obtain ⟨D,j,s,e,p,inj,q⟩ := range_size m k
  obtain ⟨h,u,v⟩ := compose_map p n
  obtain ⟨w,Y,b,y,big⟩ := l D s e h u
  obtain ⟨A,a⟩ := M.cut M.omegaOne (push j (M.env Y))
    (fun z => ∃ x, M.mem x (z 2) ∧ M.atPair (z 1) x (z 0)) (by int16410)
  change ∀ α, M.mem α A ↔ M.mem α M.omegaOne ∧ ∃ x, M.mem x Y ∧ M.atPair j x α at a
  have small := t w b A (fun _ z => ((a _).mp z).1) (fun α hα => by
    obtain ⟨_,x,hx,z⟩ := (a _).mp hα
    obtain ⟨xd,c⟩ := (y _).mp hx
    rw [← map_at p z,q _ xd,c,v _ xd])
  obtain ⟨r,m',d⟩ := restrict_map p (show M.sub Y D from fun _ h => ((y _).mp h).1)
  have eq (x) (hx : M.mem x Y) : M.app r x = M.app j x := (map_at p (d _ (m'.2 _ hx).2)).symm
  apply big
  refine ZFCModel.trans ⟨r,⟨m'.1,?_⟩,?_⟩ small
  · intro x hx
    exact ⟨(a _).mpr ⟨(m'.2 _ hx).1,x,hx,d _ (m'.2 _ hx).2⟩,(m'.2 _ hx).2⟩
  · intro x z hx hz g
    exact inj _ _ ((y _).mp hx).1 ((y _).mp hz).1 ((eq _ hx).symm.trans (g.trans (eq _ hz)))

end IU13B.ModelBT.Wadge.Rank

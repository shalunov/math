import IU13BRankCluster

/-! Every Borel event on the real of the tree is detected by an
internal countable family of countable covers of the indices. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}

def inside (M : ZFCModel.{u}) (X A n s : M.obj) :=
  ∀ y, M.mem y X → part M n y s → M.mem y A

def core (M : ZFCModel.{u}) (X A H j α : M.obj) :=
  ∃ n s x, j = M.ordered n s ∧ M.atPair H α x ∧ part M n x s ∧ inside M X A n s

theorem core_data (h : M.Map H X (M.power M.omega))
    (p : core M (M.power M.omega) A H (M.ordered n s) α) :
    part M n (M.app H α) s ∧ inside M (M.power M.omega) A n s := by
  obtain ⟨_,_,x,e,u,v,k⟩ := p
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  rw [map_at h u]
  exact ⟨v,k⟩

theorem open_good (h : M.Map H X (M.power M.omega)) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (a : M.mem A t) : Good M M.omega X (M.power M.omega) t H A := by
  obtain ⟨I,k,q⟩ := short_reals M
  obtain ⟨J,l⟩ := M.cartesian M.omega I
  obtain ⟨R,r⟩ := M.relate J X (push (M.power M.omega) (push A (M.env H)))
    (fun s => core M (s 2) (s 3) (s 4) (s 0) (s 1))
    (by unfold core inside part; int16410)
  change M.Rel J X R (core M (M.power M.omega) A H) at r
  apply good_of_cores r (count_product l (M.refl_bound _) k) a
  · intro α hα u
    obtain ⟨n,hn,v⟩ := ((top _).mp a).2 _ ((inv_iff h hα).mp u)
    obtain ⟨s,_,w⟩ := truncate hn (M.app H α)
    have hs := (q _).mpr ⟨n,hn,show M.sub s n from fun _ m => ((w _).mp m).1⟩
    refine ⟨_,(l _).mpr ⟨n,s,hn,hs,rfl⟩,n,s,_,rfl,(h.2 _ hα).2,w,?_⟩
    intro y hy t
    refine v _ hy ?_
    intro i hi
    exact ⟨fun e => ((t i).mp ((w i).mpr ⟨hi,e⟩)).2,
      fun e => ((w i).mp ((t i).mpr ⟨hi,e⟩)).2⟩
  · intro _ _ α hα u
    obtain ⟨_,_,_,_,p,v,k⟩ := u
    exact ⟨_,p,k _ (pair_domain h p).2 v⟩
  · intro x hx bad j hj
    obtain ⟨n,s,hn,_,rfl⟩ := (l _).mp hj
    obtain ⟨U,g,w⟩ := cylinder top hn x
    refine ⟨U,g,(w _).mpr ⟨hx,.self _ _ _⟩,?_⟩
    intro α hα p v
    obtain ⟨u,j⟩ := core_data h p
    have z := ((w _).mp ((inv_iff h hα).mp v)).2
    apply bad
    exact j _ hx (u.change (fun _ m => (z _ m).symm))

theorem detect (h : M.Map H X (M.power M.omega)) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (B : Generated M (M.power M.omega) t b) (a : M.mem A b) :
    Good M M.omega X (M.power M.omega) t H A :=
  good_borel h B (fun _ => open_good h top) a

end IU13B.ModelBT.Wadge.Rank

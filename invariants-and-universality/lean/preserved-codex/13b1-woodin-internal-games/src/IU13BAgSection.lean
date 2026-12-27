import IU13BAgPiece

/-! Pull an arbitrary interval function back along the greedy section.
Counting is on its image, where the expansion is injective. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel Line.Dyad
universe u
variable {M : ZFCModel.{u}} {L : Line M} {I J F f g D h : M.obj}

theorem section_domain (s : Section L I J F f g)
    (sub : M.sub D I) (size : M.Equinum D M.omegaOne) :
    ∃ A p, M.sub A (M.power M.omega) ∧ M.Equinum A M.omegaOne ∧
      M.Map p A D ∧ M.InjOn p A ∧ ∀ x, M.mem x A → M.app p x = M.app f x := by
  obtain ⟨A,a⟩ := Line.Dyad.image s.map sub
  have incl : M.sub A (M.power M.omega) := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := (a _).mp hx
    exact (s.map.2 _ (sub _ hd)).1
  obtain ⟨p,m,r⟩ := Wadge.restrict_map s.exp.map incl
  have val (x) (hx : M.mem x A) : M.app p x = M.app f x :=
    (map_at s.exp.map (r _ (m.2 _ hx).2)).symm
  have inv (x) (hx : M.mem x A) : M.mem (M.app p x) D ∧ M.app g (M.app p x) = x := by
    rw [val _ hx]
    obtain ⟨d,hd,rfl⟩ := (a _).mp hx
    rw [s.right _ (sub _ hd)]
    exact ⟨hd,rfl⟩
  have inj : M.InjOn p A := by
    intro x y hx hy eq
    exact (inv _ hx).2.symm.trans ((congrArg (M.app g) eq).trans (inv _ hy).2)
  have onto : M.Onto p A D := by
    intro d hd
    have h' := (a _).mpr ⟨d,hd,rfl⟩
    exact ⟨_,h',(val _ h').trans (s.right _ (sub _ hd))⟩
  have map : M.Map p A D := ⟨m.1,fun x hx => ⟨(inv _ hx).1,(m.2 _ hx).2⟩⟩
  have eqn : M.Equinum A D := ⟨p,map,inj,onto⟩
  exact ⟨A,p,incl,antisymm (ZFCModel.trans (small_of_equinum eqn) (small_of_equinum size))
    (ZFCModel.trans (sym_bound size) (sym_bound eqn)),map,inj,val⟩

theorem section_function (s : Section L I J F f g) (sub : M.sub D I)
    (size : M.Equinum D M.omegaOne) (map : M.Map h D I) :
    ∃ A p H, M.sub A (M.power M.omega) ∧ M.Equinum A M.omegaOne ∧ M.Map p A D ∧
      M.InjOn p A ∧ M.Map H A (M.power M.omega) ∧
      ∀ x, M.mem x A → M.app p x = M.app f x ∧
        M.app f (M.app H x) = M.app h (M.app p x) := by
  obtain ⟨A,p,a,b,m,inj,v⟩ := section_domain s sub size
  obtain ⟨u,n,r⟩ := compose_map m map
  obtain ⟨H,k,t⟩ := compose_map n s.map
  refine ⟨A,p,H,a,b,m,inj,k,fun x hx => ⟨v x hx,?_⟩⟩
  rw [t _ hx,s.right _ (n.2 _ hx).1,r _ hx]

end IU13B.ModelBT.Wadge.Rank

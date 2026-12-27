import GroupPattern1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

theorem two_cases {x : M.obj} (h : M.mem x M.two) : x = M.empty ∨ x = M.one := by
  rcases (M.mem_succ _ _).mp h with t|t
  · rcases (M.mem_succ _ _).mp t with a|a
    · exact (M.laws.empty_spec _ a).elim
    exact .inl a
  exact .inr t

/-- A genuine internal group on the model's ordinal two. -/
theorem boolean_coefficient (M : ZFCModel.{0}) :
    ∃ G : GroupCode M, Abelian G ∧ M.mem M.one G.carrier ∧ M.one ≠ G.id ∧
      ∀ x, M.mem x G.carrier → G.prod x x = G.id := by
  have h : M.one ≠ M.empty := succ_ne _ _
  obtain ⟨P,p⟩ := M.cartesian M.two M.two
  obtain ⟨r,l⟩ := M.relate P M.two (push M.empty (M.env M.one))
    (fun s => ∃ x y, s 0 = M.ordered x y ∧ (x = y → s 1 = s 2) ∧
      (x ≠ y → s 1 = s 3)) (by sets16410)
  change M.Rel P M.two r (fun z v => ∃ x y, z = M.ordered x y ∧
    (x = y → v = M.empty) ∧ (x ≠ y → v = M.one)) at l
  obtain ⟨m,e,a⟩ := ZFCModel.select l (fun z hz => by
    obtain ⟨x,y,_,_,rfl⟩ := (p _).mp hz
    by_cases q : x = y
    · exact ⟨_,empty_two M,_,_,rfl,fun _ => rfl,fun f => (f q).elim⟩
    exact ⟨_,one_two M,_,_,rfl,fun f => (q f).elim,fun _ => rfl⟩)
  have prod {x y} (hx : M.mem x M.two) (hy : M.mem y M.two) :
      (x = y → M.productAt m x y = M.empty) ∧ (x ≠ y → M.productAt m x y = M.one) := by
    obtain ⟨_,_,b,w⟩ := a _ (prod_hit p hx hy)
    obtain ⟨rfl,rfl⟩ := ordered_inj b
    exact w
  have zz := (prod (empty_two M) (empty_two M)).1 rfl
  have zo := (prod (empty_two M) (one_two M)).2 (Ne.symm h)
  have oz := (prod (one_two M) (empty_two M)).2 h
  have oo := (prod (one_two M) (one_two M)).1 rfl
  obtain ⟨q,u⟩ := M.relate M.two M.two (M.env M.empty) (fun s => s 1 = s 0) (by sets16410)
  obtain ⟨j,mj,t⟩ := ZFCModel.select u (fun _ k => ⟨_,k,rfl⟩)
  change ∀ x, M.mem x M.two → M.app j x = x at t
  have unit (x) (hx : M.mem x M.two) :
      M.productAt m M.empty x = x ∧ M.productAt m x M.empty = x := by
    rcases two_cases hx with rfl|rfl
    · exact ⟨zz,zz⟩
    exact ⟨zo,oz⟩
  have inv (x) (hx : M.mem x M.two) :
      M.productAt m (M.app j x) x = M.empty ∧ M.productAt m x (M.app j x) = M.empty := by
    rw [t _ hx]
    exact ⟨(prod hx hx).1 rfl,(prod hx hx).1 rfl⟩
  have assoc (x y z) (hx : M.mem x M.two) (hy : M.mem y M.two) (hz : M.mem z M.two) :
      M.productAt m (M.productAt m x y) z = M.productAt m x (M.productAt m y z) := by
    rcases two_cases hx with rfl|rfl <;> rcases two_cases hy with rfl|rfl <;>
      rcases two_cases hz with rfl|rfl <;> simp only [zz,zo,oz,oo]
  let G : GroupCode M := ⟨M.two,m,M.empty,j,empty_two M,⟨_,p,e⟩,mj,assoc,unit,inv⟩
  refine ⟨G,?_,one_two M,h,fun _ hx => (prod hx hx).1 rfl⟩
  intro x y hx hy
  change M.productAt m x y = M.productAt m y x
  by_cases eq : x = y
  · rw [eq]
  exact ((prod hx hy).2 eq).trans ((prod hy hx).2 (Ne.symm eq)).symm

end IU1796.Lower

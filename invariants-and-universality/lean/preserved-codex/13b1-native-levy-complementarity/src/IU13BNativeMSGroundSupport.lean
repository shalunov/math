import IU13BNativeMSSupportRows

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
variable {k B U α : M.obj}

theorem small_extension_ground_supported_function (fil : PowerFilter M B U)
    (dec : PowerDecision M B U) (hU : CompleteOn M k U)
    (scope : ∀ A, M.mem A U → M.sub A B)
    (small : Small M k A.carrier)
    (f : (extension A g).obj)
    (fm : (extension A g).Map f (check A g B) (check A g α)) :
    ∃ F Z, M.Map F B α ∧ M.mem Z U ∧ ∀ x, M.mem x Z →
      (extension A g).app f (check A g x) = check A g (M.app F x) := by
  let E := extension A g
  obtain ⟨R,r⟩ := E.relate (check A g α) (check A g B) (E.env f)
    (fun s => E.atPair (s 2) (s 1) (s 0)) (by sets16410)
  change E.Rel (check A g α) (check A g B) R (fun y x => E.atPair f x y) at r
  obtain ⟨I,_,D,rows⟩ := IU13B1.MeasureRows.rows A g R α B
  obtain ⟨O,o⟩ := M.relate A.carrier B (push α (M.env D))
    (fun s => ∃ y z, M.mem y (s 2) ∧ z = M.ordered y (s 0) ∧ M.atPair (s 3) z (s 1)) (by sets16410)
  change M.Rel A.carrier B O (fun p x => ∃ y z, M.mem y α ∧ z = M.ordered y p ∧
    M.atPair D z x) at o
  obtain ⟨Z,hZ,flat⟩ := support_rows_small (R := O) dec hU scope small
  obtain ⟨x,hx⟩ := fil.2.1 _ hZ
  have xk := scope _ hZ _ hx
  have xck : E.mem (check A g x) (check A g B) := (old_iff A g _ _).mpr xk
  have fx := fm.2 _ xck
  obtain ⟨y,yα,c⟩ := (old_members A g α _).mp fx.1
  have ry := (r.2 _ _ ((show E.mem (check A g y) (check A g α) from (old_iff A g _ _).mpr yα)) xck).mpr (c.symm ▸ fx.2)
  obtain ⟨p,pG,pDx⟩ := (rows _ yα _ xk).mp ry
  have pc : M.mem p A.carrier := (A.valid _).mpr (g.valid _ pG)
  have opx := (o.2 _ _ pc xk).mpr ⟨y,_,yα,rfl,pDx⟩
  have code x' (xz : M.mem x' Z) : ∃ y', M.mem y' α ∧ M.atPair D (M.ordered y' p) x' := by
    have e := (flat _ pc _ _ hx xz).mp opx
    obtain ⟨z,_,h,rfl,k⟩ := (o.2 _ _ pc (scope _ hZ _ xz)).mp e
    exact ⟨z,h,k⟩
  have actual x' y' (x'k : M.mem x' B) (y'α : M.mem y' α)
      (edge : M.atPair D (M.ordered y' p) x') :
      E.atPair f (check A g x') (check A g y') :=
    (r.2 _ _ (show E.mem (check A g y') (check A g α) from (old_iff A g _ _).mpr y'α) (show E.mem (check A g x') (check A g B) from (old_iff A g _ _).mpr x'k)).mp
      ((rows _ y'α _ x'k).mpr ⟨_,pG,edge⟩)
  obtain ⟨F,s⟩ := M.relate B α (push Z (push D (push p (M.env y))))
    (fun q => (M.mem (q 0) (q 2) ∧ ∃ z, z = M.ordered (q 1) (q 4) ∧
       M.atPair (q 3) z (q 0)) ∨ (¬M.mem (q 0) (q 2) ∧ q 1 = q 5))
    (by sets16410)
  change M.Rel B α F (fun x y' =>
    (M.mem x Z ∧ ∃ z, z = M.ordered y' p ∧ M.atPair D z x) ∨
      (¬M.mem x Z ∧ y' = y)) at s
  obtain ⟨FMap,read⟩ := s.map (by
    intro x xk'
    by_cases hx' : M.mem x Z
    · obtain ⟨v,vα,pv⟩ := code _ hx'
      refine ⟨v,vα,.inl ⟨hx',_,rfl,pv⟩,?_⟩
      rintro w wα (⟨_,_,rfl,pw⟩|⟨hn,_⟩)
      · apply check_injective A g
        exact (map_at fm (actual _ _ xk' wα pw)).symm.trans (map_at fm (actual _ _ xk' vα pv))
      · exact (hn hx').elim
    · refine ⟨y,yα,.inr ⟨hx',rfl⟩,?_⟩
      rintro v _ (⟨h,_⟩|⟨_,eq⟩)
      · exact (hx' h).elim
      · exact eq)
  refine ⟨F,Z,FMap,hZ,fun a ha => ?_⟩
  have ak := scope _ hZ _ ha
  rcases read _ ak with ⟨_,_,rfl,pf⟩|⟨p,_⟩
  · exact map_at fm (actual _ _ ak (FMap.2 _ ak).1 pf)
  · exact (p ha).elim

end IU13B1.Large

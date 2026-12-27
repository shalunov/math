import IU13BLzInsep

/-! A countable list of requirements also keeps both coordinates bounded. -/
namespace IU13B.ModelBT.Line.Lz
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {L : Line M} {X g r F : M.obj}

def Bounded (M : ZFCModel.{u}) (L : Line M) (g F : M.obj) : Prop :=
  (∃ D a, M.mem D F ∧ M.mem a L.X ∧ ∀ x, M.mem x D → L.lt a (M.app g x)) ∧
  (∃ D a, M.mem D F ∧ M.mem a L.X ∧ ∀ x, M.mem x D → L.lt (M.app g x) a)

theorem cover_relation {P : M.obj → M.obj → Prop} (u : M.Rel M.omega X r P)
    (v : ∀ x, M.mem x X → ∃ i, M.mem i M.omega ∧ P i x) :
    ∃ K, Book M M.omega X K ∧ ∀ F, Hits M K F →
      ∃ D i, M.mem D F ∧ M.mem i M.omega ∧ ∀ x, M.mem x D → P i x := by
  obtain ⟨s,h⟩ := M.relate M.omega (M.power X) (push X (M.env r))
    (fun a => ∀ x, M.mem x (a 1) ↔ M.mem x (a 2) ∧ M.atPair (a 3) (a 0) x) (by int16410)
  change M.Rel M.omega (M.power X) s (fun q U =>
    ∀ x, M.mem x U ↔ M.mem x X ∧ M.atPair r q x) at h
  obtain ⟨c,k,j⟩ := small_image h (M.refl_bound _) (fun _ _ _ _ _ _ a b =>
    M.laws.ext _ _ fun z => (a z).trans (b z).symm)
  have hc : Cover M M.omega X c := by
    refine ⟨k,fun _ m => (M.laws.power_spec _ _).mp ((j _).mp m).1,?_⟩
    intro x hx
    obtain ⟨i,m,p⟩ := v x hx
    obtain ⟨V,a⟩ := M.cut X (push r (M.env i)) (fun s => M.atPair (s 1) (s 2) (s 0)) (by int16410)
    exact ⟨V,(j _).mpr ⟨(M.laws.power_spec _ _).mpr (fun _ q => ((a _).mp q).1),
      i,m,a⟩,(a _).mpr ⟨hx,(u.2 _ _ m hx).mpr p⟩⟩
  refine ⟨M.singleton c,one_book hc,fun _ H => ?_⟩
  obtain ⟨D,V,m,n,p⟩ := hits_one H
  obtain ⟨_,i,t,w⟩ := (j _).mp n
  exact ⟨D,i,m,t,fun x hx => (u.2 _ _ t ((w _).mp (p _ hx)).1).mp ((w _).mp (p _ hx)).2⟩

theorem bounding_book (l : L.Valid) (hg : M.Map g X L.X) :
    ∃ K, Book M M.omega X K ∧ ∀ F, Hits M K F → Bounded M L g F := by
  obtain ⟨N,hN,_,_,big⟩ := l.archimedean
  obtain ⟨r,h⟩ := M.relate M.omega X (push g (push N (M.env L.order)))
    (fun a => ∃ y z, M.atPair (a 2) (a 1) y ∧ M.atPair (a 3) (a 0) z ∧
      M.atPair (a 4) y z) (by int16410)
  change M.Rel M.omega X r (fun i x => ∃ y z, M.atPair g x y ∧ M.atPair N i z ∧ L.lt y z) at h
  obtain ⟨K,k,u⟩ := cover_relation h fun x hx => by
    obtain ⟨i,m,d⟩ := big _ (hg.2 _ hx).1
    exact ⟨i,m,_,_,(hg.2 _ hx).2,(hN.2 _ m).2,d⟩
  obtain ⟨s,H⟩ := M.relate M.omega X
    (push g (push N (push L.order (push L.plus (M.env L.z)))))
    (fun a => ∃ y z p v, M.atPair (a 2) (a 1) y ∧ M.atPair (a 3) (a 0) z ∧
      p = M.ordered y z ∧ M.atPair (a 5) p v ∧ M.atPair (a 4) (a 6) v) (by int16410)
  change M.Rel M.omega X s (fun i x => ∃ y z p v, M.atPair g x y ∧ M.atPair N i z ∧
      p = M.ordered y z ∧ M.atPair L.plus p v ∧ L.lt L.z v) at H
  obtain ⟨P,hp,plus,_⟩ := l.tables
  obtain ⟨J,j,w⟩ := cover_relation H fun x hx => by
    have m := (hg.2 _ hx).1
    obtain ⟨n,hn,e⟩ := l.neg _ m
    obtain ⟨i,hi,a⟩ := big n hn
    have y := (hN.2 _ hi).1
    have d := add_shift l a m
    rw [l.add_comm _ _ hn m,e,l.add_comm _ _ y m] at d
    exact ⟨i,hi,_,_,_,_,(hg.2 _ hx).2,(hN.2 _ hi).2,rfl,
      (plus.2 _ ((hp _).mpr ⟨_,_,m,y,rfl⟩)).2,d⟩
  obtain ⟨Z,z,a,b⟩ := join_books k j
  refine ⟨Z,z,fun F hit => ⟨?_,?_⟩⟩
  · obtain ⟨D,i,m,n,v⟩ := w F (hit_sub hit b)
    have e := (hN.2 _ n).1
    obtain ⟨q,t,q'⟩ := l.neg _ e
    refine ⟨D,q,m,t,fun x hx => ?_⟩
    obtain ⟨y,u,_,d,f,g',rfl,p,r'⟩ := v _ hx
    rw [map_at hg f]
    have h' := (pair_domain hN g').2
    apply unshift l t (pair_domain hg f).2 h'
    rw [l.add_comm _ _ t h',←map_at hN g',q',map_at hN g']
    have eq : L.add y u = d := map_at plus p
    exact eq.symm ▸ r'
  · obtain ⟨D,i,m,n,v⟩ := u F (hit_sub hit a)
    refine ⟨D,_,m,(hN.2 _ n).1,fun x hx => ?_⟩
    obtain ⟨y,d,f,g',p⟩ := v _ hx
    rw [map_at hg f,map_at hN g']
    exact p

end IU13B.ModelBT.Line.Lz

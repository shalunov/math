import IU13BLzCovers

/-! Closure of the cover criterion under countable internal unions,
relative complements and generation by open sets. -/
namespace IU13B.ModelBT.Line.Lz
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X Y t g A b s e : M.obj}

theorem collect_books (he : M.Map e M.omega s)
    (hs : ∀ U, M.mem U s → Good M M.omega X Y t g U) :
    ∃ K, Book M M.omega X K ∧ ∀ i, M.mem i M.omega →
      ∃ J, M.sub J K ∧ Detect M M.omega X Y t g (M.app e i) J := by
  let C := M.power (M.power X)
  obtain ⟨r,h⟩ := M.relate M.omega (M.power C)
    (push e (push M.omega (push X (push Y (push t (M.env g))))))
    (fun a => ∃ A, M.atPair (a 2) (a 0) A ∧
      Detect M (a 3) (a 4) (a 5) (a 6) (a 7) A (a 1))
    (by apply D.some; apply D.both; · apply D.atPair
        apply def_detect)
  change M.Rel M.omega (M.power C) r (fun i J =>
    ∃ U, M.atPair e i U ∧ Detect M M.omega X Y t g U J) at h
  obtain ⟨f,hf,d⟩ := select h fun i hi => by
    obtain ⟨J,u⟩ := hs _ (he.2 i hi).1
    exact ⟨J,book_mem u.1,_,(he.2 _ hi).2,u⟩
  have j (i) (hi : M.mem i M.omega) : Detect M M.omega X Y t g (M.app e i) (M.app f i) := by
    obtain ⟨U,a,u⟩ := d i hi
    rw [map_at he a]
    exact u
  obtain ⟨R,H⟩ := M.relate M.omega C (M.env f)
    (fun a => ∃ J, M.atPair (a 2) (a 0) J ∧ M.mem (a 1) J) (by int16410)
  change M.Rel M.omega C R (fun i c => ∃ J, M.atPair f i J ∧ M.mem c J) at H
  obtain ⟨K,k,q⟩ := small_union H (M.refl_bound _) (fun i hi D w =>
    ZFCModel.trans (sub_bound (b := M.app f i) fun x m => by
      obtain ⟨_,_,a,z⟩ := (w _).mp m
      exact (map_at hf a).symm ▸ z) (j i hi).1.1)
  refine ⟨K,⟨k,?_⟩,fun i hi => ⟨_,?_,j i hi⟩⟩
  · intro c m
    obtain ⟨_,i,hi,J,a,z⟩ := (q _).mp m
    exact (j i hi).1.2 _ ((map_at hf a).symm ▸ z)
  · exact fun c m => (q c).mpr ⟨(M.laws.power_spec _ _).mp (hf.2 _ hi).1 _ m,
      i,hi,_,(hf.2 _ hi).2,m⟩

theorem union_cover (hg : M.Map g X Y) (he : M.Map e M.omega s) (u : UnionOf M e A) :
    ∃ c, Cover M M.omega X c ∧ ∀ U, M.mem U c →
      (∃ i, M.mem i M.omega ∧ ∀ x, M.mem x U → InverseAt M g x (M.app e i)) ∨
      (∀ x, M.mem x U → ¬InverseAt M g x A) := by
  obtain ⟨r,h⟩ := M.relate M.omega (M.power X) (push e (push X (M.env g)))
    (fun a => ∃ V, M.atPair (a 2) (a 0) V ∧ ∀ x, M.mem x (a 3) →
      (M.mem x (a 1) ↔ ∃ y, M.atPair (a 4) x y ∧ M.mem y V)) (by int16410)
  change M.Rel M.omega (M.power X) r (fun i U => ∃ V, M.atPair e i V ∧ ∀ x,
    M.mem x X → (M.mem x U ↔ InverseAt M g x V)) at h
  obtain ⟨C,small,j⟩ := small_image h (M.refl_bound _) (by
    rintro i _ U V a b ⟨P,p,m⟩ ⟨Q,q,n⟩
    have eq := (map_at he p).symm.trans (map_at he q)
    subst Q
    exact M.laws.ext _ _ fun x => ⟨fun k =>
      let hx := (M.laws.power_spec _ _).mp a _ k
      (n x hx).mpr ((m x hx).mp k), fun k =>
      let hx := (M.laws.power_spec _ _).mp b _ k
      (m x hx).mpr ((n x hx).mp k)⟩)
  obtain ⟨B,_,v⟩ := inverse_set (M := M) g X A
  obtain ⟨Z,w⟩ := difference (M := M) X B
  obtain ⟨c,k,p⟩ := small_add small Z
  refine ⟨c,⟨k,?_,?_⟩,?_⟩
  · intro U m
    rcases (p _).mp m with y|rfl
    · exact (M.laws.power_spec _ _).mp ((j _).mp y).1
    · exact fun _ a => ((w _).mp a).1
  · intro x hx
    by_cases a : M.mem x B
    · obtain ⟨i,hi,z⟩ := (u _).mp ((inv_iff hg hx).mp ((v _ hx).mp a))
      obtain ⟨U,m,q⟩ := inverse_set (M := M) g X (M.app e i)
      exact ⟨U,(p _).mpr (.inl ((j _).mpr ⟨(M.laws.power_spec _ _).mpr m,
        i,hi,_,(he.2 _ hi).2,q⟩)),(q _ hx).mpr ((inv_iff hg hx).mpr z)⟩
    · exact ⟨Z,(p _).mpr (.inr rfl),(w _).mpr ⟨hx,a⟩⟩
  · intro U m
    rcases (p _).mp m with y|rfl
    · obtain ⟨sU,i,hi,V,eV,q⟩ := (j _).mp y
      refine .inl ⟨i,hi,?_⟩
      rw [map_at he eV]
      exact fun x hx => (q x ((M.laws.power_spec _ _).mp sU _ hx)).mp hx
    · exact .inr fun x hx a =>
        ((w _).mp hx).2 ((v _ ((w _).mp hx).1).mpr a)

theorem good_union (hg : M.Map g X Y) (he : M.Map e M.omega s)
    (hs : ∀ U, M.mem U s → Good M M.omega X Y t g U) (u : UnionOf M e A) :
    Good M M.omega X Y t g A := by
  obtain ⟨K,k,j⟩ := collect_books he hs
  obtain ⟨c,hc,w⟩ := union_cover hg he u
  obtain ⟨Z,hz,z,m⟩ := join_books k (one_book hc)
  refine ⟨Z,hz,fun F p link hit hp cl => ?_⟩
  have read (i) (hi : M.mem i M.omega) : ∃ D, M.mem D F ∧ ∀ x, M.mem x D → (InverseAt M g x (M.app e i) ↔ M.mem p (M.app e i)) := by
    obtain ⟨J,a,d⟩ := j i hi
    exact d.2 F p link (hit_sub (hit_sub hit z) a) hp cl
  by_cases q : M.mem p A
  · obtain ⟨i,hi,a⟩ := (u _).mp q
    obtain ⟨D,f,r⟩ := read i hi
    refine ⟨D,f,fun x hx => ⟨fun _ => q,fun _ => ?_⟩⟩
    obtain ⟨y,hy,v⟩ := (r x hx).mpr a
    exact ⟨y,hy,(u _).mpr ⟨i,hi,v⟩⟩
  · obtain ⟨D,U,d,a,i⟩ := hits_one (hit_sub hit m)
    rcases w U a with ⟨n,hn,r⟩|r
    · obtain ⟨E,f,s'⟩ := read n hn
      obtain ⟨x,hx,kx⟩ := link.2.2 D E d f
      exact (q ((u _).mpr ⟨n,hn,(s' x kx).mp (r _ (i x hx))⟩)).elim
    · exact ⟨D,d,fun x hx => ⟨fun a' => (r _ (i _ hx) a').elim,fun v => (q v).elim⟩⟩

theorem good_borel (hg : M.Map g X Y) (B : Generated M Y t b)
    (op : ∀ A, M.mem A t → Good M M.omega X Y t g A)
    (ha : M.mem A b) : Good M M.omega X Y t g A := by
  obtain ⟨s,h⟩ := M.cut (M.power Y) (push M.omega (push X (push Y (push t (M.env g)))))
    (fun a => Good M (a 1) (a 2) (a 3) (a 4) (a 5) (a 0)) (by apply def_good)
  have w (V) : M.mem V s ↔ M.sub V Y ∧ Good M M.omega X Y t g V :=
    (h V).trans (and_congr (M.laws.power_spec _ _) Iff.rfl)
  have sub (V) (m : M.mem V s) := ((w _).mp m).1
  have o : M.sub t s := fun _ m => (w _).mpr ⟨B.sigma.sets _ (B.opens _ m),op _ m⟩
  suffices S : SigmaOn M Y s from ((w _).mp (B.least _ S o _ ha)).2
  refine ⟨sub,(w Y).mpr ⟨fun _ m => m,M.empty,⟨small_one (x := Y)
    (fun _ m => (M.laws.empty_spec _ m).elim),fun _ m => (M.laws.empty_spec _ m).elim⟩,?_⟩,?_,?_⟩
  · intro F p f _ hp _
    obtain ⟨D,d⟩ := f.1
    exact ⟨D,d,fun x m => ⟨fun _ => hp,fun _ =>
      (inv_iff hg (f.2.1 D d x m)).mpr (hg.2 _ (f.2.1 _ d x m)).1⟩⟩
  · intro V hv
    obtain ⟨_,K,k,j⟩ := (w V).mp hv
    obtain ⟨W,c⟩ := difference (M := M) Y V
    refine ⟨W,(w W).mpr ⟨fun _ m => ((c _).mp m).1,K,k,?_⟩,c⟩
    intro F p f a hp cl
    obtain ⟨D,d,r⟩ := j F p f a hp cl
    refine ⟨D,d,fun x hx => ?_⟩
    have m := f.2.1 D d x hx
    rw [inv_iff hg m,c,c,← inv_iff (A := V) hg m,r x hx]
    exact and_congr (iff_of_true (hg.2 _ m).1 hp) Iff.rfl
  · intro i hi
    obtain ⟨U,m,u⟩ := union_set hi sub
    exact ⟨U,(w _).mpr ⟨m,good_union hg hi (fun _ a => ((w _).mp a).2) u⟩,u⟩

end IU13B.ModelBT.Line.Lz

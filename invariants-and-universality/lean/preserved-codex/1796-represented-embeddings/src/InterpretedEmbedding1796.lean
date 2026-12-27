import WorldTopology1796

/-! Equivalence of the six Boolean graph laws plus injectivity and an
actual group embedding on the interpreted carriers with a named graph. -/
noncomputable section
namespace IU1796.Groups
open Filter Topology EastonBV EastonBV.Name IU1794.Extension FixedCardinal.SectionHost
open Points
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {A D : WTests.{u}} {a : Local M A} {d : Local M D}
  {F x y v w : W.{u}}

theorem edge_equiv (p : G.holds (edge A D F x y)) (ex : Same G x v) (ey : Same G y w) :
    G.holds (edge A D F v w) := by
  obtain ⟨h,k⟩ := G.inf.mp p
  obtain ⟨g,l⟩ := G.inf.mp h
  have e : Same G (pair x y) (pair v w) :=
    G.mono (pair_congr inf_le_left inf_le_right) (G.meet ex ey)
  exact G.meet (G.meet (In.move g ex (reflexive _ _)) (In.move l ey (reflexive _ _)))
    (In.move k e (reflexive _ _))

def Named (s : Base G a) (t : Base G d) : Prop :=
  letI := s.basis.topology
  letI := t.basis.topology
  ∃ f : Points G a →* Points G d, IsEmbedding f ∧
    ∃ F : W.{u}, Own M F ∧ ∀ x y, In G (pair x.raw y.raw) F ↔ f x = y

theorem read_into (s : Base G a) (t : Base G d) (h : Into G D A) : Named s t := by
  let _ := s.basis.topology
  let _ := t.basis.topology
  let _ := s.basis.isTopologicalGroup
  let _ := t.basis.isTopologicalGroup
  obtain ⟨F,hf,⟨⟨⟨⟨⟨tot,uniq⟩,one⟩,prod⟩,cont⟩,refl'⟩,inj⟩ := h
  have image (x : Points G a) : ∃ y : Points G d, G.holds (edge A D F x.raw y.raw) := by
    obtain ⟨y,hy,e⟩ := tot _ x.owned x.full
    have ey := (G.inf.mp (G.inf.mp e).1).2
    exact ⟨make d y hy ey,edge_equiv e (reflexive _ _) (Same.symm (raw_make d y hy ey))⟩
  choose f ef using image
  have result (x : Points G a) (y : Points G d) (e : G.holds (edge A D F x.raw y.raw)) :
      f x = y := Points.ext (uniq _ x.owned _ (f x).owned _ y.owned ⟨ef _,e⟩)
  let g : Points G a →* Points G d :=
    { toFun := f
      map_one' := result _ _ (edge_equiv one (Same.symm unit) (Same.symm unit))
      map_mul' := fun x y => result _ _ (edge_equiv
        (prod _ x.owned _ (f x).owned _ y.owned _ (f y).owned ⟨ef _,ef _⟩)
        (Same.symm (mul _ _)) (Same.symm (mul _ _))) }
  refine ⟨g,⟨IsTopologicalGroup.isInducing_iff_nhds_one.mpr ?_,?_⟩,F,hf,fun x y => ?_⟩
  · refine s.basis_at.ext (t.basis_at.comap g) ?_ ?_
    · intro i _
      obtain ⟨j,hj,e⟩ := refl' i.val i.property
      exact ⟨⟨j,hj⟩,trivial,fun x hx => e _ x.owned _ (f x).owned ⟨ef x,hx⟩⟩
    · intro i _
      obtain ⟨j,hj,e⟩ := cont i.val i.property
      exact ⟨⟨j,hj⟩,trivial,fun x hx => e _ x.owned _ (f x).owned ⟨ef x,hx⟩⟩
  · intro x y e
    change f x = f y at e
    exact Points.ext (inj _ x.owned _ y.owned _ (f y).owned (e ▸ ef x) (ef y))
  · refine ⟨fun e => result _ _ (G.meet (G.meet x.full y.full) e),?_⟩
    rintro rfl
    exact (G.inf.mp (ef x)).2

theorem into_read (s : Base G a) (t : Base G d) (h : Named s t) : Into G D A := by
  let _ := s.basis.topology
  let _ := t.basis.topology
  let _ := s.basis.isTopologicalGroup
  let _ := t.basis.isTopologicalGroup
  obtain ⟨f,hf,F,ho,e⟩ := h
  have edge_f (x : Points G a) : G.holds (edge A D F x.raw (f x).raw) :=
    G.meet (G.meet x.full (f x).full) ((e x _).mpr rfl)
  have app (x : W.{u}) (hx : Own M x) (y : W.{u}) (hy : Own M y)
      (p : G.holds (edge A D F x y)) :
      ∃ z : Points G a, Same G z.raw x ∧ Same G (f z).raw y := by
    obtain ⟨mx,my⟩ := G.inf.mp (G.inf.mp p).1
    let z := make a x hx mx
    let r := make d y hy my
    have ex := raw_make a x hx mx
    have ey := raw_make d y hy my
    have eq : f z = r := (e _ _).mp (G.inf.mp
      (edge_equiv p (Same.symm ex) (Same.symm ey))).2
    exact ⟨z,ex,by rw [eq]; exact ey⟩
  have bas := IsTopologicalGroup.isInducing_iff_nhds_one.mp hf.isInducing
  refine ⟨F,ho,⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · intro x hx mx
    let z := make a x hx mx
    exact ⟨_,(f z).owned,edge_equiv (edge_f z) (raw_make a x hx mx) (reflexive _ _)⟩
  · rintro x hx y hy z hz ⟨p,q⟩
    obtain ⟨u,ux,uy⟩ := app _ hx _ hy p
    obtain ⟨v,vx,vz⟩ := app _ hx _ hz q
    have eq : u = v := Points.ext (Same.trans ux (Same.symm vx))
    subst v
    exact Same.trans (Same.symm uy) vz
  · have k := edge_f 1
    rw [map_one] at k
    exact edge_equiv k unit unit
  · rintro x hx y hy v hv w hw ⟨p,q⟩
    obtain ⟨u,ux,uy⟩ := app _ hx _ hy p
    obtain ⟨r,rv,rw'⟩ := app _ hv _ hw q
    have k := edge_f (u*r)
    rw [map_mul] at k
    exact edge_equiv k (mul_congr ux rv) (mul_congr uy rw')
  · intro i hi
    have m := (t.basis_at.comap f).mem_of_mem (i := ⟨i,hi⟩) trivial
    rw [← bas] at m
    obtain ⟨j,_,g⟩ := s.basis_at.mem_iff.mp m
    refine ⟨_,j.property,?_⟩
    rintro x hx y hy ⟨p,q⟩
    obtain ⟨z,zx,zy⟩ := app _ hx _ hy p
    exact In.move (g (show z ∈ U G a j from
      In.move q (Same.symm zx) (reflexive _ _))) zy (reflexive _ _)
  · intro i hi
    have m := s.basis_at.mem_of_mem (i := ⟨i,hi⟩) trivial
    rw [bas] at m
    obtain ⟨j,_,g⟩ := (t.basis_at.comap f).mem_iff.mp m
    refine ⟨_,j.property,?_⟩
    rintro x hx y hy ⟨p,q⟩
    obtain ⟨z,zx,zy⟩ := app _ hx _ hy p
    exact In.move (g (show z ∈ f ⁻¹' U G d j from
      In.move q (Same.symm zy) (reflexive _ _))) zx (reflexive _ _)
  · intro x hx y hy z hz p q
    obtain ⟨u,ux,uz⟩ := app _ hx _ hz p
    obtain ⟨v,vy,vz⟩ := app _ hy _ hz q
    have eq : u = v := hf.injective (Points.ext (Same.trans uz (Same.symm vz)))
    subst v
    exact Same.trans (Same.symm ux) vy

theorem embedding_iff (s : Base G a) (t : Base G d) : Into G D A ↔ Named s t :=
  ⟨read_into s t,into_read s t⟩

end IU1796.Groups

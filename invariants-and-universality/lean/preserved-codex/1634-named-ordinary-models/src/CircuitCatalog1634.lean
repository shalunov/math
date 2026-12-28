import InternalRanks1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (U : Space M) {X Y Z W D A B E P G K F S H I L R J Q V T C O a b c n i j k m x y z w : ZFSet.{u}}

include U in
theorem catalog_pair (xm : X ∈ M) (ym : Y ∈ M) (bm : b ∈ M) (o : OrdinalSet b)
    (w : Below M (prod b b) b) (p : Below M X b) (q : Below M Y b) :
    Below M (prod X Y) b := by
  obtain ⟨F,fm,f⟩ := p
  obtain ⟨G,gm,g⟩ := q
  let H := relation (prod X Y) (prod b b) (fun t u =>
    ∃ x ∈ X, ∃ y ∈ Y, ∃ i ∈ b, ∃ j ∈ b, t = pair x y ∧ u = pair i j ∧ pair x i ∈ F ∧ pair y j ∈ G)
  have k := (((two fm gm).cons xm).cons ym).cons bm
  have z := U.prod xm ym
  have e := U.prod bm bm
  have v := (k.cons e).cons z
  have hm : H ∈ M := relation_mem U z e k (by space_def U v)
  apply least_index U z e bm o w hm
  · intro t h
    obtain ⟨x,a,y,b,rfl⟩ := mem_prod.mp h
    obtain ⟨i,l,_⟩ := f.1.2 _ a
    obtain ⟨j,r,_⟩ := g.1.2 _ b
    have p := (pair_mem_prod.mp (f.1.1 l)).2
    have q := (pair_mem_prod.mp (g.1.1 r)).2
    have t := pair_mem_prod.mpr ⟨p,q⟩
    exact ⟨_,t,rel_mem.mpr ⟨h,t,_,a,_,b,_,p,_,q,rfl,rfl,l,r⟩⟩
  intro _ _ _ h m
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,l,r⟩ := rel_mem.mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,e,l',r'⟩ := rel_mem.mp m
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact pair_inj.mpr ⟨f.2 _ _ _ l l',g.2 _ _ _ r r'⟩

include U in
theorem catalog_matrices (wm : omega ∈ M) (bm : b ∈ M) (o : OrdinalSet b) (p : Pow M omega Y)
    (h : Below M Y b) (e : Below M grid omega) (q : Pow M grid V) : Below M V b := by
  obtain ⟨F,fm,k⟩ := e
  have g := U.prod wm wm
  let R := relation V Y (fun A z => ∀ i ∈ grid, ∀ j ∈ omega,
    pair i j ∈ F → (i ∈ A ↔ j ∈ z))
  have w := (two fm g).cons wm
  have s := (w.cons p.1).cons q.1
  have rm : R ∈ M := relation_mem U q.1 p.1 w (by space_def U s)
  apply least_index U q.1 p.1 bm o h rm
  · intro A i
    have m := ((q.2 _).mp i).1
    let z := ZFSet.sep (fun j => ∃ x ∈ A, pair x j ∈ F) omega
    have t := two m fm
    have zm : z ∈ M := coded U wm t (by space_def U t; exact input.up)
    have a := (p.2 z).mpr ⟨zm,fun _ l => (mem_sep.mp l).1⟩
    refine ⟨_,a,rel_mem.mpr ⟨i,a,?_⟩⟩
    intro x _ j u y
    refine ⟨fun n => mem_sep.mpr ⟨u,x,n,y⟩,?_⟩
    intro v
    obtain ⟨_,_,w,m⟩ := mem_sep.mp v
    exact k.2 _ _ _ m y ▸ w
  intro x y z u l
  obtain ⟨m,_,r⟩ := rel_mem.mp u
  obtain ⟨n,_,t⟩ := rel_mem.mp l
  apply ZFSet.ext
  intro i
  by_cases j : i ∈ grid
  · obtain ⟨_,a,_⟩ := k.1.2 i j
    have e := (pair_mem_prod.mp (k.1.1 a)).2
    exact (r _ j _ e a).trans (t _ j _ e a).symm
  exact iff_of_false (fun a => j (((q.2 _).mp m).2 a)) (fun a => j (((q.2 _).mp n).2 a))

end IU1634.Internal

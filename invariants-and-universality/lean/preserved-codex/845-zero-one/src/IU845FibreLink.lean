import IU845Generators
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}

/-- Padding unused codes uses only a single point in the specified fibre. -/
theorem enumerate (Z : ZF M) (hq : QuotientMap w C Y q) (hy : y ∈ₘ Y) :
    ∃ e, MapOn w C e ∧ ∀ x, x ∈ₘ C → (At q x y ↔ ∃ i, i ∈ₘ w ∧ At e i x) := by
  obtain ⟨f,hf,inj⟩ := hq.2.2 y hy
  obtain ⟨t,ty⟩ := hq.2.1 y hy
  let R (i x : M) := At f x i ∨ (x = t ∧ ¬ ∃ u, At f u i)
  have d : D (fun v : Fin 2 → M => R (v 0) (v 1)) := by unfold R; by_formula
  obtain ⟨e,he,eiff⟩ := Z.formGraph w R (fun x => x ∈ₘ C) d (by
    intro i _
    by_cases ne : ∃ u, At f u i
    · obtain ⟨u,ui⟩ := ne
      exact ⟨u,.inl ui,fun v r => r.elim (fun h => inj _ _ _ h ui)
        (fun bad => (bad.2 ⟨u,ui⟩).elim)⟩
    exact ⟨t,.inr ⟨rfl,ne⟩,fun v r => r.elim (fun h => (ne ⟨v,h⟩).elim) And.left⟩)
    (by
      rintro i _ x (xi | ⟨rfl,_⟩)
      · exact (hf.pair xi).1.1
      · exact (Graph.pair hq.1 ty).1)
  refine ⟨e,he,?_⟩
  intro x xc
  constructor
  · intro xy
    obtain ⟨i,xi⟩ := hf.get ⟨xc,xy⟩
    have iw := (hf.pair xi).2
    exact ⟨i,iw,(eiff i iw x).mpr (.inl xi)⟩
  · rintro ⟨i,iw,ix⟩
    rcases (eiff i iw x).mp ix with xi|⟨rfl,_⟩
    · exact (hf.pair xi).1.2
    · exact ty

theorem quotient (Z : ZF M) (hq : QuotientMap w C Y q) (mf : IU844.Maps f C c)
    (mg : IU844.Maps g c C) (inv : ∀ x y, At f x y ↔ At g y x) :
    ∃ p, IU844.CountableQuotient w c Y p ∧
      ∀ x a y, At f x a → (At q x y ↔ At p a y) := by
  have zf := sameZF Z
  obtain ⟨p,mp,comp⟩ := mg.compose (maps.mp hq.1) zf
  have eq (x a y : M) (xa : At f x a) : At q x y ↔ At p a y := by
    have ax := (inv x a).mp xa
    obtain ⟨t,xt⟩ := Graph.get hq.1 (mf.1.domain xa)
    exact ⟨comp _ _ _ ax,fun ay => mp.1.unique (comp _ _ _ ax xt) ay ▸ xt⟩
  refine ⟨p,⟨⟨mp,?_⟩,?_⟩,eq⟩
  · intro y hy
    obtain ⟨x,xy⟩ := hq.2.1 y hy
    have xc := (Graph.pair hq.1 xy).1
    obtain ⟨a,xa⟩ := mf.1.total xc
    exact ⟨a,mf.2 _ _ xc xa,(eq _ _ _ xa).mp xy⟩
  intro y hy
  obtain ⟨e,me,enum⟩ := enumerate Z hq hy
  obtain ⟨h,mh,ef⟩ := (maps.mp me).compose mf zf
  refine ⟨h,mh,?_⟩
  intro a ac
  obtain ⟨x,ax⟩ := mg.1.total ac
  have xa := (inv x a).mpr ax
  refine (eq x a y xa).symm.trans ((enum x (mf.1.domain xa)).trans ?_)
  constructor
  · rintro ⟨i,iw,ix⟩
    exact ⟨i,iw,ef _ _ _ ix xa⟩
  · rintro ⟨i,iw,ia⟩
    obtain ⟨u,iu⟩ := Graph.get me iw
    obtain ⟨t,ut⟩ := mf.1.total (Graph.pair me iu).2
    obtain rfl := mh.1.unique (ef _ _ _ iu ut) ia
    exact ⟨i,iw,mg.1.unique ((inv _ _).mp ut) ax ▸ iu⟩
end IU845.Join

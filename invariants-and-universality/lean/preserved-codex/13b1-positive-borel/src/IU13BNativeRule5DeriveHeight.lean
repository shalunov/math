import IU13BNativeRule5DeriveOrdered

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


open IU13B1.Large.Emb IU13B1.RankClock.Critical

def DeriveEdge (V : ZFCModel.{0}) (X F i R : V.obj) :=
  ∃ p, V.mem p X ∧ V.mem p F ∧ DeriveOrdered V X p i R

theorem derive_edge_iff {X F i R : V.obj} (tr : V.isTrans X) (fx : V.mem F X)
    (ix : V.mem i X) (rx : V.mem R X) : DeriveEdge V X F i R ↔ V.atPair F i R := by
  constructor
  · rintro ⟨p,px,pf,ord⟩
    rw [(derive_ordered_iff tr px ix rx).mp ord] at pf
    exact pf
  · intro edge
    have px := tr _ fx _ edge
    exact ⟨_,px,edge,(derive_ordered_iff tr px ix rx).mpr rfl⟩

theorem derive_edge_adm (V : ZFCModel.{0}) (f i r : Nat)
    (hf : f < 11) (hi : i < 11) (hr : r < 11) :
    Adm V (fun X t => DeriveEdge V X (t f) (t i) (t r)) := by
  have p := derive_ordered_adm V 11 i r (by decide) (by omega) (by omega)
  refine (((Emb.member V 11 f).and p).some 11).congr ?_
  intro X t
  simp (disch := omega) only [DeriveEdge,Function.update_self,Function.update_of_ne]

/-- Only the upward part of the hierarchy recursion is needed:
every subset of an earlier level enters every later level. -/
private def UpwardLevels (V : ZFCModel.{0}) (X W τ : V.obj) : Prop :=
  ∀ i, V.mem i X → V.mem i τ →
    (∃ R, V.mem R X ∧ DeriveEdge V X W i R) ∧
    ∀ R, V.mem R X → DeriveEdge V X W i R →
    ∀ b, V.mem b X → V.mem b i →
    ∀ P, V.mem P X → DeriveEdge V X W b P →
    ∀ x, V.mem x X → (∀ z, V.mem z X → V.mem z x → V.mem z P) → V.mem x R

private theorem upward_test (V : ZFCModel.{0}) :
    Adm V (fun X q => UpwardLevels V X (q 0) (q 1)) := by
  have r := derive_edge_adm V 0 3 4 (by decide) (by decide) (by decide)
  have p := derive_edge_adm V 0 5 6 (by decide) (by decide) (by decide)
  have sub := ((Emb.member V 8 7).imp (Emb.member V 8 6)).all 8
  have stage := (p.imp ((sub.imp (Emb.member V 7 4)).all 7)).all 6
  have next := (r.imp (((Emb.member V 5 3).imp stage).all 5)).all 4
  exact ((Emb.member V 3 1).imp ((r.some 4).and next)).all 3

/-- An image of the short register contains every actual lower row
below α. Internal foundation supplies the least possible failure,
without external well-foundedness of the model ordinals. -/
theorem derived_image_contains_levels {τ W X Y j α A : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (wx : V.mem W X) (kx : V.mem τ X) (w : levels V τ W)
    (ao : V.Ordinal α) (a : levels V α A)
    (sub : V.sub α (V.app j τ)) (low : V.sub (V.app A α) Y) :
    ∀ i, V.mem i α → ∃ R, V.mem R Y ∧ V.atPair (V.app j W) i R ∧ V.sub (V.app A i) R := by
  obtain ⟨_,wm⟩ := w.1
  have src : UpwardLevels V X W τ := by
    intro i ix ik
    have edge := (wm.2 _ (below_top ik)).2
    have rx := derived_edge_mem tx wx edge
    refine ⟨⟨_,rx,(derive_edge_iff tx wx ix rx).mpr edge⟩,?_⟩
    intro R rX ir b bx bi P px bp x xx s
    rw [← map_at wm ((derive_edge_iff tx wx ix rX).mp ir)]
    refine (w.2 _ (below_top ik) _).mpr ⟨b,bi,?_⟩
    rw [map_at wm ((derive_edge_iff tx wx bx px).mp bp)]
    exact fun z zx => s z (tx _ xx _ zx) zx
  have dst := (e.transfer3 (upward_test V) wx kx kx).mp src
  have wy := (e.1.2 _ wx).1
  have iy (i) (ia : V.mem i α) := low _ (a.ordinals ao (at_top _ _) _ ia)
  have hit (i) (ia : V.mem i α) : ∃ R, V.mem R Y ∧ V.atPair (V.app j W) i R := by
    obtain ⟨R,ry,edge⟩ := (dst _ (iy _ ia) (sub _ ia)).1
    exact ⟨R,ry,(derive_edge_iff ty wy (iy _ ia) ry).mp edge⟩
  obtain ⟨D,d⟩ := V.cut α (push (V.app j W) (V.env A))
    (fun q => ∃ R T, V.atPair (q 1) (q 0) R ∧ V.atPair (q 2) (q 0) T ∧ ¬ V.sub T R)
    (by sets16410)
  change ∀ i, V.mem i D ↔ V.mem i α ∧
    ∃ R T, V.atPair (V.app j W) i R ∧ V.atPair A i T ∧ ¬ V.sub T R at d
  obtain ⟨_,am⟩ := a.1
  intro i ia
  obtain ⟨R,ry,ir⟩ := hit i ia
  refine ⟨R,ry,ir,?_⟩
  apply Classical.byContradiction
  intro bad
  have fail := (d _).mpr ⟨ia,R,_,ir,(am.2 _ (below_top ia)).2,bad⟩
  obtain ⟨l,ld,min⟩ := V.laws.foundation D (nonempty_set fail)
  obtain ⟨la,S,T,ls,lt,no⟩ := (d _).mp ld
  have sy := derived_edge_mem ty wy ls
  rw [← map_at am lt] at no
  apply no
  intro x xl
  have xy := low _ (a.mono ao (at_top _ _) la _ xl)
  obtain ⟨b,bl,bound⟩ := (a.2 _ (below_top la) _).mp xl
  have ba := ao.1 _ la _ bl
  obtain ⟨P,py,bp⟩ := hit _ ba
  have inc : V.sub (V.app A b) P := Classical.byContradiction fun contra =>
    min _ bl ((d _).mpr ⟨ba,P,_,bp,(am.2 _ (below_top ba)).2,contra⟩)
  exact (dst _ (iy _ la) (sub _ la)).2 S sy ((derive_edge_iff ty wy (iy _ la) sy).mpr ls)
    b (iy _ ba) bl P py ((derive_edge_iff ty wy (iy _ ba) py).mpr bp) x xy
    (fun z _ zx => inc _ (bound z zx))

end IU13B1.RankClock.Rule5

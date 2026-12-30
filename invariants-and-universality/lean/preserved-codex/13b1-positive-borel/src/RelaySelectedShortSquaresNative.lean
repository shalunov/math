import RelaySelectedShortCopyNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Compare the original partial-function tests at every common support.
The representatives are selected before the common support or test is
specified. No target limit or chart comparison is an input. -/
theorem actual_selected_short_squares
    {δ W η W' p X Y a κ A I D S Q B T f j K R V E₁ E₂ H P q H₀ ℓ θ R₀ Y₀ O N P₀ F L J C b₀ : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (h' : Inaccessible M η) (v' : levels M η W')
    (pre : Elementary M (M.app W δ) (M.app W' η) p)
    (issuer : Elementary M X Y a) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X) (ax : M.mem A (M.app W δ))
    (c : SelectedShortCarrier M (M.app W δ) κ A I D S Q B T f j K R V E₁ E₂ H P q)
    (agree : ∀ Z, M.sub Z K → M.app p Z = M.app a Z)
    (pairs : ∀ Z, M.sub Z R → M.app p Z = M.app a Z)
    (inc' : M.sub (M.app W' η) Y) (kx : M.mem κ (M.app W δ))
    (tr : M.isTrans A) (a0 : M.mem b₀ A)
    (orig : SelectedOriginal M (M.app W δ) H₀ κ ℓ θ A R₀ Y₀ j I O N D P₀ F L J Q S T C B f) :
    ∃ D' P' F' L' J' Q' S' U m,
      SelectedShortSeeds M ℓ (M.app p κ) I O N D' P' F' (M.app W' η) ∧
      SelectedDiagram M (M.app W' η) I O D' P' F' (M.app p A) L' J' Q' S' ∧
      (∀ s, M.mem s I → M.app D' s = M.app p (M.app D s)) ∧
      (∀ z, M.mem z O → M.app P' z = M.app p (M.app P₀ z)) ∧
      (∀ s, M.mem s I → M.app F' s = M.app a (M.app F s)) ∧
      (∀ s, M.mem s I → M.app S' s = M.app p (M.app S s)) ∧
      SelectedComparison M (M.app W δ) p A I O D S L J Q L' J' Q' U m ∧
      ∀ g s l t, M.mem (M.ordered g s) P → M.mem (M.ordered l t) P →
        ∃ x y, M.mem x (M.app S s) ∧ M.mem y (M.app S t) ∧
          M.app q (M.ordered g s) = M.app (M.app B s) (M.app (M.app Q s) x) ∧
          M.app q (M.ordered l t) = M.app (M.app B t) (M.app (M.app Q t) y) ∧
          (∃ r u w, M.mem r I ∧ M.atPair O s r ∧ M.atPair O t r ∧
            StageArrow M J' s r u ∧ StageArrow M J' t r w) ∧
          ∀ r u w, M.mem r I → M.atPair O s r → M.atPair O t r →
            StageArrow M J' s r u → StageArrow M J' t r w → ∀ b,
            ShortExtenderRead M (M.app a E₂) (M.ordered (M.app p g) (M.app a s))
              (M.ordered (M.app p l) (M.app a t)) b ↔
            testAt M b (M.app u (M.app (M.app Q' s) (M.app p x)))
              (M.app w (M.app (M.app Q' t) (M.app p y))) := by
  have coord := orig.seeds.coordinates
  have dr := coord.order
  have old := orig.diagrams
  have low s (si : M.mem s I) Z (sub : M.sub Z (M.app D s)) :
      M.app p Z = M.app a Z := agree _ (fun z zz =>
    (c.tuples _).mpr ⟨_,(coord.lengths.2 _ si).1,(coord.stock _ si _).mp (sub _ zz)⟩)
  obtain ⟨D',P',F',L',J',Q',S',U,m,new,d,de,pe,fe,se,sq⟩ :=
    actual_selected_comparisons h v h' v' pre issuer tx ty inc inc' kx orig.seeds ax tr a0 old low
  obtain ⟨_,_,_,_,_,tests⟩ :=
    actual_selected_mixed_short_carrier h v h' v' pre issuer tx ty inc ax c agree pairs
  refine ⟨D',P',F',L',J',Q',S',U,m,new,d,de,pe,fe,se,sq,?_⟩
  intro g s l t gs lt
  obtain ⟨si,x,xs,ex⟩ := c.represented _ _ gs
  obtain ⟨ti,y,yt,ey⟩ := c.represented _ _ lt
  refine ⟨x,y,xs,yt,ex,ey,?_,?_⟩
  · obtain ⟨r,ri,sr,tt⟩ := dr.directed _ _ si ti
    obtain ⟨u,uu⟩ := d.diagram.arrow _ _ si ri sr
    obtain ⟨w,ww⟩ := d.diagram.arrow _ _ ti ri tt
    exact ⟨r,u,w,ri,sr,tt,uu,ww⟩
  · intro r u w ri sr rt su tw b
    obtain ⟨u₀,uu⟩ := old.diagram.arrow _ _ si ri sr
    obtain ⟨w₀,ww⟩ := old.diagram.arrow _ _ ti ri rt
    have xx := ((old.rows _ si).2.map.2 _ xs).1
    have yy := ((old.rows _ ti).2.map.2 _ yt).1
    have xr := ((old.diagram.admissible _ _ _ si ri sr uu).1.2 _ xx).1
    have yr := ((old.diagram.admissible _ _ _ ti ri rt ww).1.2 _ yy).1
    have me := sq.elementary _ ri
    have atom := orig.mount.stage _ ri
    have rel := atom.2 _ _ _ _ (atom.1.map.2 _ xr).2 (atom.1.map.2 _ yr).2
    rw [tests _ _ _ _ gs lt b,ex,ey,← sq.read _ si _ xs,← sq.read _ ti _ yt,
      ← sq.commute _ _ _ _ _ si ri sr uu su xx,← sq.commute _ _ _ _ _ ti ri rt ww tw yy,
      ← orig.mount.commute _ _ _ _ si ri sr uu xx,← orig.mount.commute _ _ _ _ ti ri rt ww yy]
    cases b
    · exact rel.2.symm.trans (me.mem_iff xr yr).symm
    · exact rel.1.symm.trans ⟨congrArg _,me.2.1 _ _ xr yr⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets

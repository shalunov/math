import IUActualSurvivalEndpoint

/-!
# The original blocks realize the extension type

Even if a well-order itself is new, the graph and image of the block used
for its realization can both be taken in the ground. One name, one
earlier ordinal bound and one tail work simultaneously for all such orders.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
open CutTemplate Inner
universe u

variable {M N x s : ZFSet.{u}} {θ γ : Ordinal.{u}}

/-- The indexing well-order and its isomorphism need live only in N.
The realizing ordinal sequence and its image are in M. -/
def OriginalBlocks (M : ZFSet.{u}) (p : Certificate N θ x s) : Prop :=
  ∀ D ∈ N, ∀ E ∈ N, InternalWellOrder N D E →
    ∃ α < θ, ∃ f : ↥D ≃ α.ToType,
      (∀ i j : D, ZFSet.pair i.val j.val ∈ E ↔ f i < f j) ∧
      (∃ F ∈ N, ZFSet.IsFunc D α.toZFSet F ∧
        ∀ i : D, ∀ z, ZFSet.pair i.val z ∈ F ↔ (f i : Ordinal).toZFSet = z) ∧
      ∀ a < θ, ∃ u : Block p α,
        blockGraph u.index ∈ M ∧ blockImage u.index ∈ M ∧
        (∀ i, a < u.index i) ∧
        Direct N x θ p.c p.b p.R s u.letters ∧
        Direct N p.B θ p.c p.b p.R
          (Silver.DiagramSet p.B (levels p.B p.c) p.R (levels p.B p.b)) u.coded ∧
        (∀ i, initialRange u.letters i.val ⊆ levels x (u.index i) ∧
          initialRange u.coded i.val ⊆ levels p.B (u.index i)) ∧
        (∀ (i : Set.Iio α) (t : Expression x θ p.c (Set.Iio α)), Before i.val t →
          (t.eval u.letters).val.IsOrdinal → (t.eval u.letters).val ∈ (u.index i).toZFSet) ∧
        (∀ i (t : Expression x θ p.c (Set.Iio α)) (w : Fin t.arity → ↥(levels x θ)),
          Silver.Align p.C (levels x (u.index i)) (Subtype.val ∘ (u.letters ∘ t.slots))
            (Subtype.val ∘ w) →
          (t.eval u.letters).val ∈ (u.index i).toZFSet → t.eval u.letters = t.fn w) ∧
        (∀ j < p.c, ∀ d, j.toZFSet ∈ initialRange u.letters d ∧
          j.toZFSet ∈ initialRange u.coded d) ∧
        ∀ d, x ∈ initialRange u.coded d

theorem Certificate.originalBlocks (p : Certificate N θ x s)
    (cov : Ambient.Covered N θ) (hx : x ∈ N)
    (sub : M ⊆ N) (old : Blocks M θ p.C) : OriginalBlocks M p := by
  intro D hd E he wo
  obtain ⟨_,α,hα,f,e,g⟩ := cov.order hd he wo
  refine ⟨α,hα,f,e,g,?_⟩
  intro a ha
  obtain ⟨b,inc,gr,im,t,ht,k⟩ := old _ (max_lt ha (p.good.lt p.reps.1)) α hα
  let u : Block p α :=
    ⟨b,inc,sub gr,sub im,fun i => (max_lt_iff.mp (k i).1).2,
      fun i => (k i).2.2,t,ht,fun i => (k i).2.1⟩
  obtain ⟨l,r⟩ := u.systems cov hx hα
  exact ⟨u,gr,im,fun i => (max_lt_iff.mp (k i).1).1,l,r,u.initial_bounds,
    u.ordinal_before,u.remarkable,fun _ hj => u.named hj,fun d => (u.fixed d).2.2⟩

variable (Z : SetUniverse M) (P : InternalForcing M) {G : Set P.Conditions}
  (hg : Generic P G) (h : Satisfies M)

include Z hg h

/-- A single diagram, fixed before the choice of the new well-order.
Its representatives and every required block can be chosen in M. -/
theorem extension_original_blocks (y : extension P G) (hγ : γ.toZFSet ∈ extension P G) :
    let θ := (ordinals M).rank
    ∃ z : extension P G,
      @Formula.Realize Silver.membership _ (Silver.memberStructure (extension P G)) _
        sharpFormula.{u} ![y,z] ∧
      ∃ p : Certificate (extension P G) θ y.val z.val,
        Verified p ∧ γ < p.c ∧ p.R ∈ M ∧ Blocks M θ p.C ∧ OriginalBlocks M p ∧
        Presentation.carrier y.val ∈ levels p.B p.c ∧
        Presentation.carrier y.val ⊆ levels p.B p.c ∧ filterSet P G ∈ levels p.B p.c := by
  let W := Z.world (groundTransitive P)
  have all := (sentence_iff W).mp h
  let U := W.ground all
  have old := all_old P hg U all.forget
  have cov := all.forget.extension_covered P hg U
  have bound := ((W.genericExtension all P hg).ord _).mp hγ
  obtain ⟨q⟩ := all.forget.seed P.carrier_mem
  obtain ⟨d,hd,e,he,ls⟩ := ground_lists P U.height q.good q.small q.sub q.fixed
  obtain ⟨τ,ht,hn,eq⟩ := (mem_extension P G y.val).mp y.prop
  have recovered := recode P hg U all ht hn bound hd
    (q.stages.subset W.tr U.height he) ls
  rw [← eq] at recovered
  obtain ⟨p,un,px,sx,bl,hf,lo⟩ := recovered
  obtain ⟨j,hj,t,_⟩ := carrier_early U.height p.good p.fixed
  obtain ⟨k,hk,g⟩ := (observed.limit_iff p.B U.height.lim _).mp hf
  obtain ⟨c,b,R,hr,high,r⟩ := bl.representatives p.good U.height.infinite _
    (max_lt p.small (max_lt hj hk))
  obtain ⟨dc,m⟩ := max_lt_iff.mp high
  obtain ⟨jc,kc⟩ := max_lt_iff.mp m
  have tc := observed.monotone p.B jc.le t
  have sub := (observed.transitive p.B c).subset_of_mem tc
  have cθ := p.good.lt r.1
  have bθ := p.good.lt r.2.1
  let S := Silver.DiagramSet y.val (levels y.val c) R (levels y.val b)
  have internal : S ∈ extension P G := cov.diagram y.prop (old hr) cθ bθ
  let v : Certificate (extension P G) W.θ y.val S :=
    ⟨p,c,b,R,dc,sub (Presentation.root_mem _),r,old hr,px,sx,
      cov.diagram p.code (old hr) cθ bθ,internal,rfl⟩
  have checks := v.verified un cov y.prop
  exact ⟨⟨S,internal⟩,(extension_test Z P hg h y _).mpr ⟨v,checks⟩,v,checks,lo c r.1,hr,
    bl,v.originalBlocks cov y.prop old bl,tc,sub,observed.monotone p.B kc.le g⟩

end IU.CardinalFoundation.Survival

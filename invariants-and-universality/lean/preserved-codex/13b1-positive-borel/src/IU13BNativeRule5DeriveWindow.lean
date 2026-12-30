import IU13BNativeRule5DeriveHeight

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


open IU13B1.Large.Emb IU13B1.RankClock.Critical

private def SignedWindow (V : ZFCModel.{0}) (X W Signed B : V.obj) : Prop :=
  ∀ o, V.mem o X → (∀ z, V.mem z X → ¬V.mem z o) →
  ∀ t, V.mem t X → IsPair V X o o t →
  ∀ i, V.mem i X → ∀ R, V.mem R X → DeriveEdge V X W i R →
  ∀ p, V.mem p X → ∀ q, V.mem q X → DeriveOrdered V X q p i →
  ∀ u, V.mem u X → DeriveOrdered V X u t q →
    (V.mem u Signed → V.mem p B) ∧ (V.mem p B → V.mem p R → V.mem u Signed)

private theorem window_test (V : ZFCModel.{0}) :
    Adm V (fun X s => SignedWindow V X (s 0) (s 1) (s 2)) := by
  have last := ((Emb.member V 9 1).imp (Emb.member V 7 2)).and
    ((Emb.member V 7 2).imp ((Emb.member V 7 6).imp (Emb.member V 9 1)))
  have u := ((derive_ordered_adm V 9 4 8 (by decide) (by decide) (by decide)).imp last).all 9
  have q := (((derive_ordered_adm V 8 7 5 (by decide) (by decide) (by decide)).imp u).all 8).all 7
  have r := (((derive_edge_adm V 0 5 6 (by decide) (by decide) (by decide)).imp q).all 6).all 5
  have t := ((derive_pair_adm V 4 3 3 (by decide) (by decide) (by decide)).imp r).all 4
  exact (((Emb.member V 4 3).neg.all 4).imp t).all 3

def derivedSignedTag (V : ZFCModel.{0}) (p i : V.obj) := V.ordered V.one (V.ordered p i)

theorem derive_window_transfer {X Y j W Signed B : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (wx : V.mem W X) (sx : V.mem Signed X) (bx : V.mem B X)
    (src : ∀ i R, V.atPair W i R → ∀ p,
      (V.mem (derivedSignedTag V p i) Signed → V.mem p B) ∧
      (V.mem p B → V.mem p R → V.mem (derivedSignedTag V p i) Signed)) :
    ∀ i R, V.mem i Y → V.mem R Y → V.atPair (V.app j W) i R →
      ∀ p, V.mem p Y → V.mem (V.ordered p i) Y → V.mem (derivedSignedTag V p i) Y →
        (V.mem (derivedSignedTag V p i) (V.app j Signed) → V.mem p (V.app j B)) ∧
        (V.mem p (V.app j B) → V.mem p R → V.mem (derivedSignedTag V p i) (V.app j Signed)) := by
  have raw : SignedWindow V X W Signed B := by
    intro o ox empty t xt one i ix R rx ir p px q qx qp u ux ut
    have t1 := (isPair_iff tx ox ox xt).mp one
    rw [(derive_empty_iff tx ox).mp empty,← one_pair] at t1
    rw [(derive_ordered_iff tx ux xt qx).mp ut,(derive_ordered_iff tx qx px ix).mp qp,t1]
    exact src _ R ((derive_edge_iff tx wx ix rx).mp ir) p
  have dst := (e.transfer3 (window_test V) wx sx bx).mp raw
  intro i R iy ry ir p py qy uy
  have left := ty _ uy (V.pair V.one V.one) ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have one := ty _ left V.one ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have zero := ty _ one _ (at_top V V.empty)
  exact dst _ zero ((derive_empty_iff ty zero).mpr rfl) _ one
    ((isPair_iff ty zero zero one).mpr (one_pair V)) _ iy _ ry
    ((derive_edge_iff ty (e.1.2 _ wx).1 iy ry).mpr ir) _ py _ qy
    ((derive_ordered_iff ty qy py iy).mpr rfl) _ uy ((derive_ordered_iff ty uy one qy).mpr rfl)

theorem derived_signed_tag_iff {Cut Truth Signed : V.obj}
    (tags : FrozenTags V Cut Truth V.empty V.one Signed) (p i : V.obj) :
    V.mem (derivedSignedTag V p i) Signed ↔ V.mem (V.ordered p i) Truth := by
  refine (tags _).trans ⟨?_,fun h => .inr ⟨_,rfl,h⟩⟩
  rintro (⟨x,eq,_⟩|⟨x,eq,h⟩)
  · exact (zero_ne_one V (ordered_inj (M := V) eq).1.symm).elim
  · exact (ordered_inj (M := V) eq).2.symm ▸ h

/-- The upward implication uses monotonicity of the languages.
The reverse implication only needs the code to be below the given row.
The transitive closure of a named formula contains every name value. -/
theorem derive_source_window {δ H τ W Pack L B S a Truth Cut Signed : V.obj}
    (od : V.Ordinal δ) (h : levels V δ H)
    (td : V.mem τ δ) (w : levels V τ W)
    (lang : ∀ i, V.mem i δ → ∀ p, V.mem p (V.app L i) ↔ V.mem p Pack ∧
      ordinaryFrozenLanguagePair V (V.app H i) i p)
    (types : ∀ i, V.mem i δ → typeTruth V (V.app L i) S a (V.app B i))
    (rows : ∀ p i, V.mem (V.ordered p i) Truth ↔
      V.mem i δ ∧ V.mem p (V.app L i) ∧ V.atPair S p a)
    (tags : FrozenTags V Cut Truth V.empty V.one Signed) :
    ∀ i R, V.atPair W i R → ∀ p,
      (V.mem (derivedSignedTag V p i) Signed → V.mem p (V.app B τ)) ∧
      (V.mem p (V.app B τ) → V.mem p R → V.mem (derivedSignedTag V p i) Signed) := by
  obtain ⟨_,wm⟩ := w.1
  intro i R ir p
  have it := (pair_domain wm ir).1
  have id : V.mem i δ := ((V.mem_succ _ _).mp it).elim
    (fun lt => od.1 _ td _ lt) (fun eq => eq.symm ▸ td)
  rw [derived_signed_tag_iff tags,rows,types _ td]
  constructor
  · rintro ⟨_,pl,hit⟩
    refine ⟨?_,hit⟩
    rcases (V.mem_succ _ _).mp it with lt|rfl
    · exact native_ordinary_language_mono h od lang id td (below_top td) lt _ pl
    · exact pl
  · rintro ⟨pl,hit⟩ pr
    refine ⟨id,(lang _ id _).mpr ?_,hit⟩
    obtain ⟨pp,c,n,eq,_⟩ := (lang _ td _).mp pl
    refine ⟨pp,c,n,eq,?_⟩
    intro k x edge
    rw [← map_at wm ir,← h.agree w od (below_top td) it,eq] at pr
    have tr := h.trans od (below_top id)
    have cn := tr _ pr (V.pair c n) ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
    have nr := tr _ cn n ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
    exact .inl (derived_edge_mem tr nr edge)

end IU13B1.RankClock.Rule5

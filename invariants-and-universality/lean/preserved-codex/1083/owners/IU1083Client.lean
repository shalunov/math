import IU1083Fragment

/-!
# §10.8.3. The classical null ideal is model-dependent
Original print, new:rand:smythe55, lines 112–148.

The sole bridge parameter Realization concerns a uniform finite fragment
of single-model elementary operations. It is kept explicit. The finite
fragment in the conclusion is produced before the base model is given.
-/
noncomputable section
namespace IU1083

open IU1082 IUActualGroundForcing ZFSet MeasureTheory PiNat
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

variable {M N : Z} {c d : Cantor}

theorem old_missing (H : Data M) (hc : Cohen M c) : real c ∉ M := by
  obtain ⟨x,hx⟩ := (R_ae M H.count).exists
  exact fun h => omitted H.ctm H.an.codes hc x hx (H.ctm.random.ground_subset hx h)

theorem real_mem {X : Z} (h : Adjoins M c X) : real c ∈ X := by
  obtain ⟨_,_,_,_,hc⟩ := h
  exact hc

/-- A common extension is simultaneously a one-Cohen extension of the
original ground and the indicated Cohen extensions of the two coordinates. -/
theorem common (H : Data M) (S : next M)
    (T : ∀ H : Data M, ∀ c, Cohen M c → next (H.base.ext c))
    (h : Mutual M c d) (k : Mutual M d c) :
    Common M (H.base.ext c) (H.base.ext d) c d := by
  have hc := h.left H.base
  have hd := k.left H.base
  have hx := h.over H.base H.ar.decisions
  have hy := k.over H.base H.ar.decisions
  have hz := weave_generic h H.ar.interleave
  let X := S H c hc
  let Y := S H d hd
  let Z₁ := S H _ hz
  let U := T H c hc X d hx
  let V := T H d hd Y c hy
  have eq := iterated H.base X.base hc hx hz X.ar.compute U.ar.compute Z₁.ar.compute
  have hcx := real_mem (adjoin H.base hc X.ar.compute)
  have hdy := real_mem (adjoin H.base hd Y.ar.compute)
  have hdu := real_mem (adjoin X.base hx U.ar.compute)
  have hcv := real_mem (adjoin Y.base hy V.ar.compute)
  have xm : M ⊆ X.base.ext d := fun _ ht => X.base.sub hx (H.base.sub hc ht)
  have ym : M ⊆ Y.base.ext c := fun _ ht => Y.base.sub hy (H.base.sub hd ht)
  have uv := least X.base V.ar.compute (least H.base V.ar.compute ym hcv) (Y.base.sub hy hdy)
  have vu := least Y.base U.ar.compute (least H.base U.ar.compute xm hdu) (X.base.sub hx hcx)
  have euv : Y.base.ext c = X.base.ext d := ZFSet.ext fun _ => ⟨fun l => vu l,fun l => uv l⟩
  refine ⟨weave c d,_,adjoin H.base hz Z₁.ar.compute,?_,?_⟩
  · rw [← eq]; exact adjoin X.base hx U.ar.compute
  · rw [← eq,← euv]; exact adjoin Y.base hy V.ar.compute

/-- The fixed ordinary ideal agrees on all shared Borel codes including
the order test, independently of the presence of new Cantor points. -/
theorem shared (H : Data M) (K : Data N) (a : Code) (ha : a.raw ∈ M) (hb : a.raw ∈ N) :
    Price.mass M a = Price.mass N a ∧
    (a.raw ∈ H.ctm.random.P.carrier ↔ a.raw ∈ K.ctm.random.P.carrier) := by
  have eq := (H.agreement a ha).1.trans (K.agreement a hb).1.symm
  change _ ∧ (a.raw ∈ RandomRaw.carrier M ↔ a.raw ∈ RandomRaw.carrier N)
  have p := (ordinary M).1 a ha
  have q := (ordinary N).1 a hb
  exact ⟨eq,not_iff_not.mp (p.trans q.symm)⟩

/-- The assumption here is exactly the preparatory conclusion of finite
preservation. There is no free choice of an extension. -/
theorem family (H : Data M) (S : next M)
    (T : ∀ H : Data M, ∀ c, Cohen M c → next (H.base.ext c)) :
    Printed H.ctm := by
  obtain ⟨C,hC,inj,pairs⟩ := perfect H.base
  have hc (i : Cantor) : Cohen M (C i) := by
    have h : i ≠ fun n => !(i n) := by
      intro h
      have e := congrFun h 0
      cases k : i 0 <;> simp [k] at e
    exact (pairs _ _ h).left H.base
  let X (i : Cantor) := H.base.ext (C i)
  let K (i : Cantor) : Data (X i) := S H _ (hc i)
  have ad (i) : Adjoins M (C i) (X i) := adjoin H.base (hc i) (K i).ar.compute
  have st (i) : SameStructure M (X i) := Size.preserve H.base H.ar.ordinal (hc i)
  have over (i j) (h : i ≠ j) : Cohen (X j) (C i) :=
    (pairs j i h.symm).over H.base H.ar.decisions
  have unique : Function.Injective X := by
    intro i j e
    exact by_contra fun ne =>
      old_missing (K j) (over i j ne) (e ▸ real_mem (ad i))
  have block (i j) (h : i ≠ j) :
      Obstruction (K i).ctm.random (K j).ctm.random :=
    obstruct (K j).ctm (K i).ctm (K j).an.codes (over i j h) (real_mem (ad i))
  let i₀ : Cantor := fun _ => false
  refine ⟨ordinary M,⟨C i₀,X i₀,(K i₀).ctm,ad i₀,st i₀,ordinary _,
    obstruct H.ctm (K i₀).ctm H.an.codes (hc i₀) (real_mem (ad i₀))⟩,
    C,X,fun i => (K i).ctm,hC,inj,unique,?_,?_⟩
  · exact fun i => ⟨ad i,st i,ordinary _,
      FO.full H.base ((hc i).generic H.base) H.operations⟩
  · exact fun i j h => ⟨block i j h,block j i h.symm,common H S T (pairs i j h) (pairs j i h.symm)⟩

/-- A stronger accompanying certificate for the ideal in every single
Cohen extension and for the actual ground product filter. -/
def Verified (M : Z) : Prop :=
  ∃ H : CTM M, Printed H ∧ Price.Agreement M ∧
    (∀ c N, Adjoins M c N → Price.Agreement N ∧
      ∀ a : Code, a.raw ∈ M → Price.mass M a = Price.mass N a) ∧
    ∃ B : Base M, ∃ ho : squareOrder ∈ M, ∃ C : Cantor → Cantor,
      Continuous C ∧ Function.Injective C ∧ ∀ i j, i ≠ j →
        Generic (ProductP B ho) (productFilter (C i) (C j))

theorem verified (r : Realization) :
    ∀ᶠ (M : Z) in FO.finiteZFC, Countable (↥M) → Verified M := by
  filter_upwards [prepare r] with M t hm
  obtain ⟨H,S,T⟩ := t hm
  refine ⟨H.ctm,family H S T,H.agreement,?_,?_⟩
  · rintro x N ⟨B,hc,_,rfl,_⟩
    exact ⟨(S H x hc).agreement,fun a ha => (shared H (S H x hc) a ha (B.sub hc ha)).1⟩
  · obtain ⟨C,hC,hj,p⟩ := perfect H.base
    exact ⟨H.base,H.ar.product_mem,C,hC,hj,fun i j ne =>
      (p i j ne).generic H.base H.ar.product_mem⟩

/-- The original numbered conclusion. The one undischarged metatheorem
is Realization. In particular no specific model existence is asserted. -/
theorem printed_model_dependence_10_8_3 (r : Realization) :
    ∃ L : List FO.Instance, ∀ M : Z, FO.Theory L M → Countable (↥M) →
      ∃ H : CTM M, Printed H := by
  obtain ⟨L,t⟩ := FO.finite_iff.mp (verified r)
  refine ⟨L,fun M h hm => ?_⟩
  obtain ⟨H,k,_⟩ := t M h hm
  exact ⟨H,k⟩

end IU1083

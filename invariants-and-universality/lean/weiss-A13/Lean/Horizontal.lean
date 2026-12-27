module

public import Window

/-!
A chart has lifts only on its stabilizer domain. The correction below
is applied at a point of that domain, then conjugated by the reading lift.
The barriers themselves are global ones from BorelProof.Kernel.
-/

@[expose] public section
noncomputable section
namespace Weiss.Window

open Classical Set
open scoped Pointwise

variable {G X P : Type*} [Group G] [Group P] [MulAction G X]
  {K : Subgroup G} {Y : Set X} {V I U : Set P} {A S L F T : Set G}
  {q : ℕ} (c : Chart K Y P)

theorem norm [K.Normal] (t : G) : t ∈ Subgroup.normalizer K := by
  rw [Subgroup.normalizer_eq_top]
  exact Subgroup.mem_top _

/-- Fix a single finitely generated kernel subgroup that works for every
finite subtest, even if the test elements are very long. -/
theorem plan [K.Normal] (hv : V.Finite) (ba : BoundedBy K A) :
    ∃ F : Set G, Test F ∧ F ⊆ (K : Set G) ∧
      ∀ S : Set G, S.Finite → S ⊆ A → ∃ E : Set G,
        Test E ∧ E ⊆ (Subgroup.closure F : Set G) ∧
        ∀ x ∈ Y, ∀ g ∈ S, g ∈ c.L → ∀ r ∈ V, r*c.δ g ∈ V →
          Step E (c.rep (r*c.δ g) • x) (c.rep r • g • x) := by
  let D := c.rep '' V
  have fd : D.Finite := hv.image _
  obtain ⟨_,J,hj,jk,correct⟩ := c.control ((Envelope.of_fin fd).mul ba.1)
  let F := closeTest (⋃ r ∈ V, twist (c.rep r) J)
  have hf : Test F := toTest (hv.biUnion fun r _ => (hj.twist (c.rep r)).fin)
  have fk : F ⊆ (K : Set G) := by
    apply close_sub
    intro g hg
    obtain ⟨r,_,t⟩ := mem_iUnion₂.mp hg
    exact sub_twist jk (norm _) t
  refine ⟨F,hf,fk,?_⟩
  intro S hs sa
  have aux (w : G) : ∃ k ∈ Subgroup.closure J,
      w ∈ D*S → w ∈ c.L → ∀ x ∈ Y, w • x = c.rep (c.δ w) • (k • x) := by
    by_cases h : w ∈ D*S ∧ w ∈ c.L
    · obtain ⟨k,hk,m⟩ := correct w (mul_subset_mul (Subset.refl _) sa h.1) h.2
      exact ⟨k,hk,fun _ _ => m⟩
    exact ⟨1,Subgroup.one_mem _,fun e u => (h ⟨e,u⟩).elim⟩
  choose d hd act using aux
  let B := d '' (D*S)
  have fb : B.Finite := (fd.mul hs).image _
  have bj : B ⊆ (Subgroup.closure J : Set G) := by
    rintro _ ⟨g,_,rfl⟩
    exact hd g
  let E := closeTest (⋃ r ∈ V, twist (c.rep r) B)
  refine ⟨E,toTest (hv.biUnion fun _ _ => fb.image _),close_sub ?_,?_⟩
  · intro g hg
    obtain ⟨r,hr,t⟩ := mem_iUnion₂.mp hg
    have inc : twist (c.rep r) J ⊆ F := fun _ w =>
      subset_close (mem_iUnion₂.mpr ⟨r,hr,w⟩)
    exact Subgroup.closure_mono inc (twist_closure bj _ t)
  intro x hx g hg gl r hr rs
  have ds : c.rep r * g ∈ D*S := mul_mem_mul (mem_image_of_mem _ hr) hg
  have e := act _ ds (c.L.mul_mem (c.sect r).1 gl) x hx
  rw [c.mul _ (c.sect r).1 _ gl,(c.sect r).2,mul_smul] at e
  rw [e]
  have u : Step B x (d (c.rep r * g) • x) := ⟨_,mem_image_of_mem _ ds,rfl⟩
  exact (u.twist (c.rep (r*c.δ g))).mono
    (fun _ t => subset_close (mem_iUnion₂.mpr ⟨_,rs,t⟩))

/-- No compatibility with multiplication is assumed for the section. -/
theorem defect [K.Normal] (hv : V.Finite) (h : P) :
    ∃ B : Set G, B.Finite ∧ B ⊆ (K : Set G) ∧
    ∀ x ∈ Y, ∀ r ∈ V, Step B (c.rep r • x) ((c.rep h)⁻¹ • c.rep (h*r) • x) := by
  have fix (r : P) : ∃ k ∈ K, ∀ x ∈ Y,
      k • (c.rep r • x) = (c.rep h)⁻¹ • c.rep (h*r) • x := by
    have hr := (c.sect r).1
    have hh := (c.sect h).1
    have hs := (c.sect (h*r)).1
    obtain ⟨k,hk,e⟩ := c.pinch ((c.rep r)⁻¹ * ((c.rep h)⁻¹ * c.rep (h*r)))
      (c.L.mul_mem (c.L.inv_mem hr) (c.L.mul_mem (c.L.inv_mem hh) hs))
      (by rw [c.mul _ (c.L.inv_mem hr) _ (c.L.mul_mem (c.L.inv_mem hh) hs),
        c.inv hr,c.mul _ (c.L.inv_mem hh) _ hs,c.inv hh,(c.sect r).2,
        (c.sect h).2,(c.sect (h*r)).2,inv_mul_cancel_left,inv_mul_cancel])
    refine ⟨MulAut.conj (c.rep r) k,(Subgroup.mem_normalizer_iff.mp (norm _) k).mp hk,?_⟩
    intro x hx
    rw [MulAut.conj_apply,mul_smul,inv_smul_smul,mul_smul,← e x hx,
        mul_smul,smul_inv_smul,mul_smul]
  choose b hb ok using fix
  refine ⟨b '' V,hv.image b,?_,fun x hx r hr => ⟨_,mem_image_of_mem _ hr,ok r x hx⟩⟩
  rintro _ ⟨r,_,rfl⟩
  exact hb r

theorem distinct (h : P) (nh : h ≠ 1) {x : X} (hx : x ∈ Y) (r : P)
    {z w : X} (zl : Step (K : Set G) (c.rep r • x) z)
    (wl : Step (K : Set G) (c.rep (h*r) • x) w) :
    ¬Step (K : Set G) z w := by
  intro sw
  have back : Step (K : Set G) w (c.rep (h*r) • x) :=
    wl.flip.mono (by intro a u; simpa using K.inv_mem (show a⁻¹ ∈ K from u))
  have both : Step (K : Set G) (c.rep r • x) (c.rep (h*r) • x) :=
    (back.comp (sw.comp zl)).mono (sub_mul Subset.rfl (sub_mul Subset.rfl Subset.rfl))
  obtain ⟨a,ha,e⟩ := both
  have eq := c.unique hx (c.L.mul_mem (c.ker a ha).1 (c.sect r).1)
    (c.sect (h*r)).1 ((mul_smul a (c.rep r) x).trans e)
  rw [c.mul _ (c.ker a ha).1 _ (c.sect r).1,(c.ker a ha).2,
    one_mul,(c.sect r).2,(c.sect (h*r)).2] at eq
  exact nh (mul_right_cancel (eq.symm.trans (one_mul r).symm))


variable [MeasurableSpace X] [Countable G] [StandardBorelSpace X]

omit [StandardBorelSpace X] in
/-- Pull every cut back through a finite set of possible forward moves.
The number of sets is unchanged. -/
theorem pull (ha : BorelAction G X) {Q : Set G} (hq : Test Q)
    {B : Set X} (good : Good (Q*T*Q) q B) :
    ∃ Z : Set X, Good T q Z ∧ ∀ x ∈ Z, ∀ y, Step Q x y → y ∈ B := by
  obtain ⟨W,d,cuts,sub⟩ := good.cuts
  have inc : Q⁻¹*T*Q ⊆ Q*T*Q :=
    mul_subset_mul (mul_subset_mul (fun _ h => hq.inv (mem_inv.mp h) |>
      fun e => by simpa using e) (Subset.refl _)) (Subset.refl _)
  have cut (j : Fin q) : MeasurableSet (tube Q (W j)) ∧ Small T (tube Q (W j)) (Q.ncard*d) :=
    ⟨ha.tube Q (cuts j).1, (cuts j).2.lift_sub hq.fin inc Subset.rfl⟩
  refine ⟨_,Good.of_cuts (W := fun j => tube Q (W j)) cut,?_⟩
  intro x hx y e
  exact sub (remaining_iff.mpr ⟨mem_univ _, fun j h =>
    (remaining_iff.mp hx).2 j ⟨y,h,e.symm hq⟩⟩)

variable [K.Normal] [Group.IsNilpotent K]

/-- A single cover simultaneously synchronizes every reading in the
window. The subgroup for L and q are both fixed before S and T. -/
theorem readings (ha : BorelAction G X) (hv : V.Finite) (ba : BoundedBy K A) :
    ∃ F : Set G, ∃ q : ℕ, Test F ∧ F ⊆ (K : Set G) ∧
    ∀ S, Test S → S ⊆ A → ∀ T : Set G, Test T →
    ∃ Z : Set X, Good T q Z ∧ ∃ L : Set G, Test L ∧ L ⊆ (Subgroup.closure F : Set G) ∧
    ∃ a : X → P → X, (∀ r, Measurable fun x => a x r) ∧
      (∀ x ∈ Z, ∀ r ∈ V, Step L (c.rep r • x) (a x r)) ∧
      ∀ x ∈ Y ∩ Z, ∀ y ∈ Y ∩ Z, Step S x y → ∃ u ∈ c.image A,
        ∀ r ∈ V, r*u ∈ V → a y r = a x (r*u) := by
  obtain ⟨F,hf,fk,work⟩ := plan c hv ba
  have bar := nil_kernel ha hf fk
  let Q := closeTest (c.rep '' V)
  have hq : Test Q := toTest (hv.image _)
  refine ⟨F,packingConstant (deg (Group.nilpotencyClass K) F.ncard)+1,hf,fk,?_⟩
  intro S hs sa T ht
  obtain ⟨E,he,ef,link⟩ := work S hs.fin sa
  obtain ⟨d,W,b⟩ := bar E he ef _ (hq.sandwich ht) (fun _ _ => Subgroup.mem_top _)
  have good := Good.of_cuts (W := W) (fun j => ⟨b.measurable j,b.cut j⟩)
  obtain ⟨Z,gz,onZ⟩ := pull ha hq good
  let R := remaining univ W
  have cells := b.rest.cells ha he good.meas
  have vis : Visible (E^d) (Reach E R) := b.rest.visible he
  obtain ⟨pick,mp,hit,same⟩ := ha.pick (he.pow d) good.meas cells.borel vis
    (fun x hx => ⟨x,.refl hx⟩)
  have active (x : X) (hx : x ∈ Z) (r) (hr : r ∈ V) : c.rep r • x ∈ R :=
    onZ x hx _ ⟨c.rep r,subset_close (mem_image_of_mem _ hr),rfl⟩
  refine ⟨Z,gz,E^d,he.pow d,sub_pow ef d,fun x r => pick (c.rep r • x),
    fun r => mp.comp (ha _), fun x hx r hr => vis (hit _ (active x hx r hr)),?_⟩
  rintro x hx y hy ⟨g,hg,rfl⟩
  have gl := c.stay x hx.1 g hy.1
  refine ⟨c.δ g,⟨g,⟨sa hg,gl⟩,rfl⟩,?_⟩
  intro r hr rs
  have l := active x hx.2 _ rs
  have m := active _ hy.2 _ hr
  have e := (Reach.refl l).tail (link x hx.1 g hg gl r hr rs) m
  exact same _ m _ l ((cells.same_iff _ _).mp (.inl (cells.symm e)))

/-- One tag. L may depend on earlier component bounds. Its generator
support, which is what controls the cost, has already been fixed. -/
theorem singleTag (ha : BorelAction G X) (hv : V.Finite)
    (hf : Test F) (fk : F ⊆ (K : Set G)) (h : P) (nh : h ≠ 1) :
    ∃ q : ℕ, ∀ L, Test L → L ⊆ (Subgroup.closure F : Set G) →
    ∀ T : Set G, Test T → ∃ Z : Set X, Good T q Z ∧ ∃ b : X → Fin 16, Fibers b ∧
      ∀ x ∈ Y ∩ Z, ∀ r ∈ V, h*r ∈ V → ∀ z w : X,
      Step L (c.rep r • x) z → Step L (c.rep (h*r) • x) w → b z ≠ b w := by
  obtain ⟨B,fb,bk,defectAt⟩ := defect c hv h
  let t := c.rep h
  let J := Frame t F ∪ closeTest B
  have hj : Test J := (hf.frame t).union (toTest fb)
  have jk : J ⊆ (K : Set G) := union_subset (frame_sub (norm _) fk) (close_sub bk)
  obtain ⟨q,e⟩ := nil_exterior ha hj jk t
  refine ⟨q,?_⟩
  intro L hl lf T ht
  have lk : L ⊆ (K : Set G) := fun _ m => (Subgroup.closure_le K).mpr fk (lf m)
  let E := closeTest (twist t⁻¹ L * B * L)
  have he : Test E := toTest (((hl.twist t⁻¹).fin.mul fb).mul hl.fin)
  have lj : L ⊆ (Subgroup.closure J : Set G) := fun _ m =>
    Subgroup.closure_mono (frame_inclusion.trans subset_union_left) (lf m)
  have tj : twist t⁻¹ L ⊆ (Subgroup.closure J : Set G) := fun _ m =>
    Subgroup.closure_mono subset_union_left (frame_closure lf t (.inr m))
  have bj : B ⊆ (Subgroup.closure J : Set G) :=
    fun _ m => Subgroup.subset_closure (.inr (subset_close m))
  have ej : E ⊆ (Subgroup.closure J : Set G) := close_sub (sub_mul (sub_mul tj bj) lj)
  let Q := closeTest (L * (c.rep '' V))
  have hq : Test Q := toTest (hl.fin.mul (hv.image _))
  obtain ⟨W,d,cut,b,mb,sep⟩ := e E he ej _ (hq.sandwich ht)
  obtain ⟨Z,gz,ok⟩ := pull ha hq (Good.of_cuts cut)
  have keep (x : X) (hx : x ∈ Z) (r) (hr : r ∈ V) (z)
      (s : Step L (c.rep r • x) z) : z ∈ remaining univ W :=
    ok x hx z ((s.comp (show Step (c.rep '' V) x (c.rep r • x) from
      ⟨_,mem_image_of_mem _ hr,rfl⟩)).mono subset_close)
  refine ⟨Z,gz,b,mb,?_⟩
  intro x hx r hr hs z w sz sw eq
  have step : Step E z (t⁻¹ • w) :=
    (((sw.twist t⁻¹).comp (defectAt x hx.1 r hr)).comp (sz.symm hl)).mono subset_close
  exact distinct c h nh hx.1 r (sz.mono lk) (sw.mono lk)
    (sep z (keep x hx.2 _ hr z sz) w (keep x hx.2 _ hs w sw) eq step)


theorem tags (ha : BorelAction G X) (hv : V.Finite)
    (hf : Test F) (fk : F ⊆ (K : Set G)) (hi : I.Finite) (ni : (1:P) ∉ I) :
    ∃ q : ℕ, ∀ L, Test L → L ⊆ (Subgroup.closure F : Set G) →
    ∀ T : Set G, Test T → ∃ Z : Set X, Good T q Z ∧
      ∃ b : P → X → Fin 16, (∀ h, Fibers (b h)) ∧
      ∀ x ∈ Y ∩ Z, ∀ h ∈ I, ∀ r ∈ V, h*r ∈ V → ∀ z w : X,
      Step L (c.rep r • x) z → Step L (c.rep (h*r) • x) w → b h z ≠ b h w := by
  induction I,hi using Set.Finite.induction_on with
  | empty =>
    exact ⟨0, fun _ _ _ T _ => ⟨_,Good.full T,fun _ _ => 0,
      fun _ _ => borel_const _,fun _ _ _ h => h.elim⟩⟩
  | @insert h I _ _ ih =>
    obtain ⟨q,old⟩ := ih (fun e => ni (.inr e))
    obtain ⟨m,new⟩ := singleTag c ha hv hf fk h (fun e => ni (.inl e.symm))
    refine ⟨q+m,?_⟩
    intro L hl lf T ht
    obtain ⟨Z,gz,b,mb,prev⟩ := old L hl lf T ht
    obtain ⟨W,gw,d,md,next⟩ := new L hl lf T ht
    refine ⟨_,gz.inter gw,fun j => if j=h then d else b j,?_,?_⟩
    · intro j
      dsimp only
      split
      · exact md
      · exact mb _
    intro x hx j hj
    dsimp only
    by_cases e : j=h
    · subst j
      rw [ite_eq_left rfl]
      exact next x ⟨hx.1,hx.2.2⟩
    · rw [ite_eq_right e]
      exact prev x ⟨hx.1,hx.2.1⟩ j (hj.resolve_left e)

end Weiss.Window
end
end

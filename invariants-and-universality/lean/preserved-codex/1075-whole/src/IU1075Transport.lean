import IU1075Tape

/-! Work on the entire inverse image of one conjugacy orbit. It is
already invariant. Read a quotient value by its Borel graph, without
selecting any individual arrow from one output to another. -/
namespace IU1075
open MeasureTheory MulAction Function Set
open IUPostPopa (D₀ Above N P pr)
open scoped Classical
variable {G Q X : Type} [Group G] [Group Q] [MulAction G X]
  (π : G →* Q) (F : Subgroup Q)

def arrow (y z : X) (d : D₀ F) : Prop :=
  ∃ b : P π F, b.val • y = z ∧ pr π F b = d

theorem arrow_unique {y z : X} (hy : projected π y = F) {d e : D₀ F}
    (hd : arrow π F y z d) (he : arrow π F y z e) : d = e := by
  obtain ⟨b,hb,rfl⟩ := hd
  obtain ⟨a,ha,rfl⟩ := he
  have mem : π (a⁻¹ * b : P π F).val ∈ F := by
    apply (show projected π y ≤ F from hy.le)
    refine Subgroup.mem_map.mpr ⟨_,mem_stabilizer_iff.mpr ?_,rfl⟩
    change (a.val⁻¹ * b.val) • y = y
    rw [mul_smul,hb,←ha,inv_smul_smul]
  have h : pr π F (a⁻¹ * b) = 1 :=
    (QuotientGroup.eq_one_iff (N := F.subgroupOf (N F))
      (π.subgroupComap (N F) (a⁻¹ * b))).mpr mem
  rw [map_mul,map_inv,inv_mul_eq_one] at h
  exact h.symm

theorem arrow_exists {y z : X} (hy : projected π y = F) (hz : projected π z = F)
    (h : z ∈ orbit G y) : ∃ d, arrow π F y z d := by
  obtain ⟨b,rfl⟩ := mem_orbit_iff.mp h
  rw [projected_smul,hy] at hz
  have hn : π b ∈ N F := Subgroup.mem_normalizer_iff_map_conj_eq.mpr hz
  let a : P π F := ⟨b,hn⟩
  exact ⟨pr π F a,a,rfl,rfl⟩

theorem arrow_mul {x y z : X} {d e : D₀ F}
    (h : arrow π F y z d) (k : arrow π F x y e) :
    arrow π F x z (d*e) := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨a,ha,rfl⟩ := k
  exact ⟨b*a,(mul_smul b.val a.val x).trans (by rw [ha,hb]),map_mul _ _ _⟩

variable [Countable G] [Countable Q] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableConstSMul G X]
  {Γ Y : Type} [Group Γ] [MeasurableSpace Y] [MulAction Γ Y] [MeasurableConstSMul Γ Y]

theorem graph_read (U : Set Y) (mU : MeasurableSet U)
    (inv : ∀ g : Γ, ∀ x ∈ U, g • x ∈ U)
    (p : Y → X) (mp : Measurable p) (hp : ∀ x ∈ U, projected π (p x) = F)
    (move : ∀ g : Γ, ∀ x ∈ U, p (g • x) ∈ orbit G (p x)) :
    ∃ c : Γ → Y → D₀ F, (∀ g, Measurable[inferInstance, ⊤] (c g)) ∧
      (∀ g h x, c (g*h) x = c g (h • x) * c h x) ∧
      ∀ g, ∀ x ∈ U, ∃ b : G, b • p x = p (g • x) ∧ Above π F b (c g x) := by
  let : MeasurableSpace (D₀ F) := ⊤
  have : Countable (D₀ F) :=
    (QuotientGroup.mk'_surjective (F.subgroupOf (N F))).countable
  let test (g : Γ) (x : Y) (d : D₀ F) :=
    (x ∈ U → arrow π F (p x) (p (g • x)) d) ∧ (x ∉ U → d = 1)
  have all (g : Γ) : ∃ c : Y → D₀ F, Measurable c ∧ ∀ x, test g x (c x) := by
    have m (d : D₀ F) : MeasurableSet {x | test g x d} := by
      have a : MeasurableSet {x | arrow π F (p x) (p (g • x)) d} :=
        (Measurable.exists fun b : P π F =>
          ((mp.const_smul b.val).eq (mp.comp (measurable_const_smul g))).and measurable_const).setOf
      exact (mU.imp a).inter (mU.compl.imp (measurable_const.setOf))
    have ex (x : Y) : ∃ d, test g x d := by
      by_cases h : x ∈ U
      · obtain ⟨d,hd⟩ := arrow_exists π F (hp x h) (hp _ (inv g x h)) (move g x h)
        exact ⟨d,fun _ => hd,fun k => (k h).elim⟩
      exact ⟨1,fun k => (h k).elim,fun _ => rfl⟩
    obtain ⟨c,mc,hc⟩ := IU1077.select_borel (test g) m ex
    exact ⟨c,measurable_to_countable' mc,hc⟩
  choose c mc hc using all
  refine ⟨c,mc,?_,?_⟩
  · intro g h x
    by_cases hx : x ∈ U
    · apply arrow_unique π F (hp _ hx) ((hc _ _).1 hx)
      rw [mul_smul]
      exact arrow_mul π F ((hc _ _).1 (inv h x hx)) ((hc _ _).1 hx)
    have hn : h • x ∉ U := fun k => hx (by simpa using inv h⁻¹ _ k)
    rw [(hc _ _).2 hx,(hc _ _).2 hn,(hc _ _).2 hx,one_mul]
  intro g x hx
  obtain ⟨b,hb,e⟩ := (hc g x).1 hx
  exact ⟨b.val,hb,b.property,e⟩

omit [MeasurableConstSMul Γ Y] in
theorem section_over_orbit (onto : Surjective π)
    (μ : Measure Y) (f : Y → X) (mf : Measurable f)
    (fib : ∀ y, {x | f x = y}.Countable)
    (move : ∀ g : Γ, ∀ x, f (g • x) ∈ orbit G (f x))
    (h : ∀ᵐ x ∂μ, projected π (f x) ∈ orbit Q F) :
    ∃ (U : Set Y) (p : Y → X), MeasurableSet U ∧ (∀ᵐ x ∂μ, x ∈ U) ∧
      (∀ g : Γ, ∀ x ∈ U, g • x ∈ U) ∧ Measurable p ∧
      (∀ y, {x ∈ U | p x = y}.Countable) ∧ (∀ x ∈ U, projected π (p x) = F) ∧
      ∀ g : Γ, ∀ x ∈ U, p (g • x) ∈ orbit G (p x) := by
  let U := {x | projected π (f x) ∈ orbit Q F}
  have m : Measurable (fun x => projected π (f x)) := (projected_borel π).comp mf
  have mU : MeasurableSet U := (orbit_borel Q (Subgroup Q)) |> (m.prodMk measurable_const)
  have inv (g : Γ) (x : Y) (hx : x ∈ U) : g • x ∈ U := by
    obtain ⟨a,ha⟩ := mem_orbit_iff.mp (move g x)
    obtain ⟨q,hq⟩ := mem_orbit_iff.mp hx
    exact mem_orbit_iff.mpr ⟨π a * q,by rw [mul_smul,hq,←projected_smul,ha]⟩
  let R (x : Y) (a : G) := x ∈ U → π a • F = projected π (f x)
  have mR (a : G) : MeasurableSet {x | R x a} :=
    mU.imp (measurableSet_eq_fun measurable_const m)
  have ex (x : Y) : ∃ a, R x a := by
    by_cases hx : x ∈ U
    · obtain ⟨q,hq⟩ := mem_orbit_iff.mp hx
      obtain ⟨a,rfl⟩ := onto q
      exact ⟨a,fun _ => hq⟩
    exact ⟨1,fun k => (hx k).elim⟩
  obtain ⟨w,mw,hw⟩ := IU1077.select_borel R mR ex
  let : MeasurableSpace G := ⊤
  let p (x : Y) := (w x)⁻¹ • f x
  have cf (y : X) : {x ∈ U | f x = y}.Countable := (fib y).mono fun _ hx => hx.2
  refine ⟨U,p,mU,h,inv,IUPostPopa.measurable_adjustment (measurable_to_countable' mw) mf,
    IUPostPopa.countable_fibers cf w,?_,?_⟩
  · intro x hx
    unfold p
    rw [projected_smul,map_inv,←hw x hx,inv_smul_smul]
  intro g x _
  obtain ⟨a,ha⟩ := mem_orbit_iff.mp (move g x)
  exact mem_orbit_iff.mpr ⟨(w (g • x))⁻¹ * (a * w x),by
    simp only [p,mul_smul,smul_inv_smul,ha]⟩

end IU1075

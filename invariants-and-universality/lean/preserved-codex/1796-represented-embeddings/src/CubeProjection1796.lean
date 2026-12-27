import InterpretedEmbedding1796

/-! The same ordinary Add(ω,κ) filter as in the generic theorem also
projects to the regular-open cube used by the group obstruction. The two
readings agree bit by bit on all the canonical Cohen reals. -/
noncomputable section
namespace IU1796.Cube
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1794 IU1794.Extension
open FixedCardinal.SectionHost
universe u
abbrev Coord := Color K.{u} × N.{u}
abbrev Position := K.{u}.out × ℕ
abbrev Condition := IU1794.Extension.Add K.{u}

def coordEquiv : Color K.{u} ≃ K.{u}.out :=
  (Cardinal.eq.mp ((mk_ord_toType K).trans (Cardinal.mk_out K).symm)).some

def position : Coord.{u} ≃ Position.{u} := Equiv.prodCongr coordEquiv digits

theorem finite (p : Condition.{u}) : p.graph.Finite := by
  have inj : Set.InjOn Prod.fst p.graph := by
    rintro ⟨x,b⟩ h ⟨y,c⟩ g (e : x = y)
    subst y
    exact Prod.ext rfl (p.functional h g)
  exact Set.finite_coe_iff.mp (lt_aleph0_iff_finite.mp
    ((mk_image_eq_of_injOn Prod.fst p.graph inj).symm.trans_lt p.small))

def image (p : Condition.{u}) : C.{u} :=
  FixedCardinal.Cohen.basic ((finite p).image (fun i => (position i.1,i.2))).toFinset

theorem mem_image (p : Condition.{u}) (x : Position.{u} → Bool) :
    x ∈ FixedCardinal.Cohen.carrier (image p) ↔ ∀ i b, (i,b) ∈ p.graph → x (position i) = b := by
  rw [image,FixedCardinal.Cohen.mem_basic]
  simp only [Set.Finite.mem_toFinset]
  constructor
  · exact fun h i b g => h _ ⟨(i,b),g,rfl⟩
  · rintro h _ ⟨⟨i,b⟩,g,rfl⟩
    exact h _ _ g

open scoped Classical in
def point (p : Condition.{u}) (i : Position.{u}) : Bool :=
  decide ((position.symm i,true) ∈ p.graph)

theorem point_mem (p : Condition.{u}) : point p ∈ FixedCardinal.Cohen.carrier (image p) := by
  rw [mem_image]
  intro i b h
  classical
  cases b with
  | false =>
    simp only [point,decide_eq_false_iff_not,Equiv.symm_apply_apply]
    exact fun g => Bool.false_ne_true (p.functional h g)
  | true => simpa only [point,decide_eq_true_eq,Equiv.symm_apply_apply] using h

theorem mono : Monotone image.{u} := by
  intro p q h x hx
  exact (mem_image q x).mpr fun i b e => (mem_image p x).mp hx _ _ (h e)

theorem refine (p : Condition.{u}) (b : C.{u}) (h : ⊥ < image p ⊓ b) :
    ∃ q ≤ p, image q ≤ b := by
  classical
  obtain ⟨x,hx⟩ := FixedCardinal.Cohen.nonempty_carrier h.ne'
  change x ∈ FixedCardinal.Cohen.carrier (image p) ∧ x ∈ FixedCardinal.Cohen.carrier b at hx
  obtain ⟨s,k⟩ := FixedCardinal.Cohen.cylinder_basis (FixedCardinal.Cohen.isOpen_carrier b) hx.2
  let q : Condition.{u} :=
    { graph := {p | position p.1 ∈ s ∧ x (position p.1) = p.2}
      functional := fun a c => a.2.symm.trans c.2
      small := by
        apply lt_aleph0_iff_finite.mpr
        apply Set.finite_coe_iff.mpr
        refine (s.finite_toSet.preimage position.injective.injOn).subset ?_
        rintro _ ⟨i,hi,rfl⟩
        exact hi.1 }
  have agree : ∀ {i a c}, (i,a) ∈ p.graph → (i,c) ∈ q.graph → a = c :=
    fun hp hq => ((mem_image p x).mp hx.1 _ _ hp).symm.trans hq.2
  refine ⟨IU1637Cohen.merge le_rfl p q agree,Set.subset_union_left,?_⟩
  intro y hy
  apply k
  intro t ht
  obtain ⟨i,rfl⟩ := position.surjective t
  exact (mem_image _ y).mp hy i _ (Or.inr ⟨ht,rfl⟩)

def cube : IU1794.Extension.Presentation Condition.{u} C.{u} where
  image := image
  pos p := lt_of_le_not_ge bot_le fun h => h (point_mem p)
  mono := mono
  refine := refine

def real (i : Color K.{u}) : W.{u} :=
  Power.bits (κ := ℵ₀) fun n => FixedCardinal.Cohen.coord (coordEquiv i) (digits n)

theorem bit {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Condition.{u}}
    (p : Projects cube H G) (i : Color K.{u}) (n : N.{u}) :
    In G (checked _ n) (real i) ↔ ∃ t ∈ H.carrier, ((i,n),true) ∈ t.graph := by
  unfold In real
  rw [Power.mem_bits,p]
  refine exists_congr fun t => and_congr_right fun _ => ⟨?_,?_⟩
  · intro h
    have e : point t (position (i,n)) = true :=
      FixedCardinal.Cohen.mem_coord.mp (h (point_mem t))
    simpa only [point,Equiv.symm_apply_apply,decide_eq_true_eq] using e
  · intro h x hx
    exact FixedCardinal.Cohen.mem_coord.mpr ((mem_image _ x).mp hx (i,n) true h)

end IU1796.Cube

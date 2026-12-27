import WorldGroup1796

/-! Topology on the generic carrier. All intersection, refinement and
conjugation witnesses are chosen among the local labels. Separation uses
the donor truth theorem for the meet over the whole base. -/
noncomputable section
namespace IU1796.Groups
open Filter Topology EastonBV EastonBV.Name IU1794.Extension FixedCardinal.SectionHost
open scoped Pointwise
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {A : WTests.{u}} {h : Local M A}

namespace Points
def U (G : Generic M C.{u}) {A : WTests.{u}} (h : Local M A) (i : Trace M Label.{u}) :
    Set (Points G h) := {x | In G x.raw (A.U i.val)}

theorem one_mem (i : Trace M Label.{u}) : (1 : Points G h) ∈ U G h i :=
  In.move (G.mono (A.identity i.val).ge G.top) (Same.symm unit) (reflexive _ _)

theorem mem_iff (i : Trace M Label.{u}) (x : Points G h) :
    x ∈ U G h i ↔ Belongs x.val (value G (A.U i.val) (h.test _ i.property)) := by
  rw [← x.recover]
  exact Iff.rfl
end Points

open Points
structure Base (G : Generic M C.{u}) {A : WTests.{u}} (h : Local M A) : Prop where
  ne : Nonempty (Trace M Label.{u})
  inter : ∀ i j, ∃ k, U G h k ⊆ U G h i ∩ U G h j
  diff : ∀ i, ∃ j, ∀ x ∈ U G h j, ∀ y ∈ U G h j, x⁻¹ * y ∈ U G h i
  conjugate : ∀ x : Points G h, ∀ i, ∃ j, ∀ y ∈ U G h j, x * y * x⁻¹ ∈ U G h i
  sep : ∀ x : Points G h, (∀ i, x ∈ U G h i) → x = 1

theorem base_of (A : WTests.{u}) (p : Based A) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Local M A, Base G h := by
  obtain ⟨_,_,inter,conj,sep⟩ := p
  choose k hk using inter
  choose j hj using A.refine
  choose l hl using conj
  have t (x : W.{u}) := Truth.allS fun i => Truth.atom (mem x (A.U i))
  unfold Truth at t
  have ne : Nonempty Label.{u} := Cardinal.mk_ne_zero_iff.mp
    ((Cardinal.mk_ord_toType K).trans_ne
      (Cardinal.aleph0_pos.trans FixedCardinal.fixedK_uncountable).ne')
  obtain ⟨a⟩ := ne
  filter_upwards [has a,diagonalS fun i => diagonalS fun q => has (k i q),
    diagonalS fun i => has (j i),diagonalS fun i => diagonal fun x => has (l i x),
    diagonal t] with M ha ki ji li tt G h
  refine ⟨⟨⟨a,ha⟩⟩,?_,?_,?_,?_⟩
  · intro i q
    refine ⟨⟨_,ki _ i.property _ q.property⟩,fun x hx => ?_⟩
    exact G.inf.mp (G.mono (hk _ _ x.raw) hx)
  · intro i
    refine ⟨⟨_,ji _ i.property⟩,fun x hx y hy => ?_⟩
    exact In.move (G.mono (hj _ x.raw y.raw) (G.meet hx hy))
      (Same.symm (mul_congr (inv x) (reflexive G y.raw))) (reflexive _ _)
  · intro x i
    refine ⟨⟨_,li _ i.property _ x.owned⟩,fun y hy => ?_⟩
    exact In.move (G.mono (hl _ _ _ ) (G.meet x.full hy))
      (Same.symm (mul_congr (mul x y) (inv x))) (reflexive _ _)
  · intro x hx
    exact Points.ext (Same.trans (G.mono (sep x.raw)
      (G.meet x.full ((tt _ x.owned G).mpr fun i hi => hx ⟨i,hi⟩))) (Same.symm unit))

namespace Base
variable (s : Base G h)

include s in
theorem shrink (i : Trace M Label.{u}) : ∃ j, U G h j ⊆ U G h i ∧
    ∀ x ∈ U G h j, x⁻¹ ∈ U G h i := by
  obtain ⟨j,g⟩ := s.diff i
  exact ⟨j,fun y hy => by simpa only [inv_one,one_mul] using g _ (one_mem j) y hy,
    fun x hx => by simpa only [mul_one] using g x hx _ (one_mem j)⟩

@[instance_reducible] def basis (s : Base G h) : GroupFilterBasis (Points G h) where
  sets := Set.range (U G h)
  nonempty := ⟨_,s.ne.some,rfl⟩
  inter_sets := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    obtain ⟨k,e⟩ := s.inter i j
    exact ⟨_,⟨k,rfl⟩,e⟩
  one' := by rintro _ ⟨i,rfl⟩; exact one_mem i
  mul' := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,g⟩ := s.diff i
    obtain ⟨k,a,b⟩ := s.shrink j
    refine ⟨_,⟨k,rfl⟩,?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    simpa only [inv_inv] using g _ (b x hx) y (a hy)
  inv' := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,_,g⟩ := s.shrink i
    exact ⟨_,⟨j,rfl⟩,fun x hx => g x hx⟩
  conj' := by
    rintro x _ ⟨i,rfl⟩
    obtain ⟨j,g⟩ := s.conjugate x i
    exact ⟨_,⟨j,rfl⟩,fun y hy => g y hy⟩

theorem basis_at (s : Base G h) :
    letI := s.basis.topology
    (𝓝 (1 : Points G h)).HasBasis (fun _ : Trace M Label.{u} => True) (U G h) := by
  let _ := s.basis.topology
  constructor
  intro V
  rw [s.basis.nhds_one_hasBasis.mem_iff]
  exact ⟨fun ⟨_,⟨i,e⟩,g⟩ => ⟨i,trivial,e ▸ g⟩,fun ⟨i,_,g⟩ => ⟨_,⟨i,rfl⟩,g⟩⟩

theorem separated (s : Base G h) :
    letI := s.basis.topology
    T2Space (Points G h) := by
  let _ := s.basis.topology
  let _ := s.basis.isTopologicalGroup
  apply IsTopologicalGroup.t2Space_of_one_sep
  intro x hx
  obtain ⟨i,e⟩ := not_forall.mp (mt (s.sep x) hx)
  exact ⟨_,s.basis_at.mem_of_mem (i := i) trivial,e⟩

end Base
end IU1796.Groups

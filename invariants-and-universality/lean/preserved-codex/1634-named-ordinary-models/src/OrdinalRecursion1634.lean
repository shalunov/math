import ProductContinuum1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a X R F Z i : ZFSet.{u}}

/- Rows are determined by the union of earlier rows, with the
empty union at the first ordinal. All approximations lie in M. -/
def Earlier (M F i x : ZFSet.{u}) := ∃ j ∈ M, j ∈ i ∧ pair j x ∈ F
def PastRows (M X F i : ZFSet.{u}) := ZFSet.sep (Earlier M F i) X

def ByRule (M X R F i x : ZFSet.{u}) :=
  ∃ D ∈ M, (∀ t ∈ M, t ∈ D ↔ t ∈ X ∧ Earlier M F i t) ∧ pair D x ∈ R

def ValidAt (M X R F i : ZFSet.{u}) :=
  ∀ x ∈ M, x ∈ X → (pair i x ∈ F ↔ ByRule M X R F i x)
def ValidThrough (M X R F i : ZFSet.{u}) :=
  ∀ j ∈ M, j ∈ i ∨ j = i → ValidAt M X R F j
def History (M a X R : ZFSet.{u}) :=
  relation a X (fun i x => ∃ F ∈ M, ValidThrough M X R F i ∧ pair i x ∈ F)

theorem byOrdinal {C : ZFSet.{u} → Prop} (o : OrdinalSet a)
    (step : ∀ i ∈ a, (∀ j ∈ i, C j) → C i) : ∀ i ∈ a, C i := by
  intro i hi
  by_contra k
  obtain ⟨j,u,m,t⟩ := (o.least (d := fun j => ¬ C j) ⟨i,hi,k⟩).exists
  exact m (step j u (fun z a => Classical.byContradiction (t z a)))

include B
theorem Ground.past (hx : X ∈ M) (hf : F ∈ M) (hi : i ∈ M) :
    PastRows M X F i ∈ M := B.sep hx (by unfold Earlier; internal_def)

theorem Ground.history (ha : a ∈ M) (hx : X ∈ M) (hr : R ∈ M) :
    History M a X R ∈ M := by
  apply B.rel ha hx
  unfold ValidThrough ValidAt ByRule Earlier
  internal_def

theorem Ground.byRule (hx : X ∈ M) (hf : F ∈ M) (hi : i ∈ M) (R x) :
    ByRule M X R F i x ↔ pair (PastRows M X F i) x ∈ R := by
  constructor
  · rintro ⟨D,m,h,p⟩
    have e : D = PastRows M X F i := by
      apply ZFSet.ext
      intro t
      rw [PastRows,mem_sep]
      exact ⟨fun k => (h _ (B.transitive m k)).mp k,
        fun k => (h _ (B.transitive hx k.1)).mpr k⟩
    exact e ▸ p
  exact fun t => ⟨_,B.past hx hf hi,fun _ _ => mem_sep,t⟩

omit B in
theorem past_eq (h : ∀ j ∈ i, ∀ x ∈ X, pair j x ∈ F ↔ pair j x ∈ Z) :
    PastRows M X F i = PastRows M X Z i := by
  apply ZFSet.ext
  intro x
  rw [PastRows,PastRows,mem_sep,mem_sep]
  refine and_congr_right (fun u => ?_)
  exact ⟨fun ⟨j,m,l,p⟩ => ⟨j,m,l,(h j l x u).mp p⟩,
    fun ⟨j,m,l,p⟩ => ⟨j,m,l,(h j l x u).mpr p⟩⟩

theorem history_agree (ha : a ∈ M) (o : OrdinalSet a) (hx : X ∈ M) (R) :
    ∀ i ∈ a, ∀ F ∈ M, ValidThrough M X R F i → ∀ Z ∈ M, ValidThrough M X R Z i →
      ∀ x ∈ X, pair i x ∈ F ↔ pair i x ∈ Z := by
  refine byOrdinal (C := fun i => ∀ F ∈ M, ValidThrough M X R F i → ∀ Z ∈ M, ValidThrough M X R Z i → ∀ x ∈ X, pair i x ∈ F ↔ pair i x ∈ Z) o ?_
  intro i hi ih F fm u Z zm v x w
  have im := B.transitive ha hi
  have xm := B.transitive hx w
  have e : PastRows M X F i = PastRows M X Z i := by
    apply past_eq
    intro j hj
    exact ih _ hj F fm (fun z m k => u z m (.inl
      (k.elim (fun l => o.2.1 _ hi _ hj _ l) (fun l => l.symm ▸ hj))))
      Z zm (fun z m k => v z m (.inl
        (k.elim (fun l => o.2.1 _ hi _ hj _ l) (fun l => l.symm ▸ hj))))
  rw [u i im (.inr rfl) x xm w,v i im (.inr rfl) x xm w,B.byRule hx fm im,
    B.byRule hx zm im,e]

end IU1634.Internal

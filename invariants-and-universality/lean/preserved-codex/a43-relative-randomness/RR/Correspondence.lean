import RR.Atoms
import Mathlib.Analysis.Convex.Topology
open Set
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Cube
namespace RR.Laws
noncomputable section
open scoped Classical

/-- An index returns an integer on a binary name. Validity of a returned
finite-law code is independent of the name. -/
def answer (c : Expr) (valid : ℕ → Prop) (n : ℕ) : Set Tape :=
  {r | valid n ∧ Evaluates (tapeNat r) c 0 n}

theorem answer_open (c : Expr) (valid : ℕ → Prop) (n : ℕ) :
    IsOpen (answer c valid n) := by
  rw [isOpen_iff_forall_mem_open]
  rintro r ⟨v,e⟩
  obtain ⟨t,h,u⟩ := (records_exact _ _ _ _).mpr e
  refine ⟨PiNat.cylinder r t,?_,PiNat.isOpen_cylinder (fun _ : ℕ => Bool) _ _,
    PiNat.self_mem_cylinder _ _⟩
  intro s g
  exact ⟨v,(records_exact _ _ _ _).mp ⟨t,
    Enum.valid_transfer h (fun i hi => congrArg Bool.toNat
      (PiNat.mem_cylinder_iff.mp g i hi).symm),u⟩⟩

variable (π : Tape → Point) (c : Expr) (valid : ℕ → Prop)
def total (x : Point) := ∀ r, π r = x → ∃ n, r ∈ answer c valid n
def values (x : Point) : Set ℕ := {n | ∃ r, π r = x ∧ r ∈ answer c valid n}

theorem nearby (hπ : Continuous π) {x : Point} (h : total π c valid x) :
    (values π c valid x).Finite ∧ ∃ U : Set Point, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, total π c valid y ∧ values π c valid y ⊆ values π c valid x := by
  let B (n : values π c valid x) := answer c valid n.val
  have cv : π ⁻¹' {x} ⊆ ⋃ n, B n := by
    intro r hr
    obtain ⟨n,u⟩ := h r hr
    exact mem_iUnion.mpr ⟨⟨n,r,hr,u⟩,u⟩
  have k := (isClosed_singleton.preimage hπ : IsClosed (π ⁻¹' {x})).isCompact
  obtain ⟨s,hs⟩ := k.elim_finite_subcover B (fun _ => answer_open _ _ _) cv
  have f : values π c valid x ⊆ Subtype.val '' (s : Set (values π c valid x)) := by
    rintro n ⟨r,t,w⟩
    obtain ⟨a,ha,g⟩ := Set.mem_iUnion₂.mp (hs (show r ∈ π ⁻¹' {x} from t))
    exact ⟨a,ha,evaluates_unique g.2 w.2⟩
  let D := ⋃ a ∈ s, B a
  have o : IsOpen D := isOpen_iUnion fun _ => isOpen_iUnion fun _ => answer_open _ _ _
  have b : IsClosed (π '' Dᶜ) := (o.isClosed_compl.isCompact.image hπ).isClosed
  refine ⟨((Finset.finite_toSet s).image _).subset f,(π '' Dᶜ)ᶜ,b.isOpen_compl,?_,?_⟩
  · rintro ⟨r,w,t⟩
    exact w (hs (show r ∈ π ⁻¹' {x} from t))
  intro y hy
  have hit (r : Tape) (g : π r = y) : r ∈ D := by
    by_contra u
    exact hy ⟨r,u,g⟩
  constructor
  · intro r g
    obtain ⟨a,_,v⟩ := Set.mem_iUnion₂.mp (hit r g)
    exact ⟨a.val,v⟩
  rintro n ⟨r,t,w⟩
  obtain ⟨a,_,v⟩ := Set.mem_iUnion₂.mp (hit r t)
  exact (evaluates_unique v.2 w.2 : a.val = n) ▸ a.property

abbrev Moment := ℕ → ℝ
def allowed (M : ℕ → Moment) (x : Point) (v : Moment) :=
  total π c valid x → v ∈ convexHull ℝ (M '' values π c valid x)

theorem closed_graph (M : ℕ → Moment) (hπ : Continuous π) :
    IsClosed {p : Point × Moment | allowed π c valid M p.1 p.2} := by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  rintro ⟨x,w⟩ h
  change ¬ (total π c valid x → w ∈ convexHull ℝ (M '' values π c valid x)) at h
  obtain ⟨v,u⟩ := not_imp.mp h
  obtain ⟨f,V,o,xv,g⟩ := nearby π c valid hπ v
  refine ⟨V ×ˢ (convexHull ℝ (M '' values π c valid x))ᶜ,?_,
    o.prod ((f.image M).isClosed_convexHull ℝ).isOpen_compl,⟨xv,u⟩⟩
  rintro ⟨y,t⟩ ⟨d,ne⟩ l
  obtain ⟨a,b⟩ := g y d
  exact ne (convexHull_mono (Set.image_mono b) (l a))

/-- Simultaneous constraints for all indices. -/
theorem closed_all (M : ℕ → Moment) (hπ : Continuous π)
    (rows : ℕ → Point → Moment) (hr : ∀ i, Continuous (rows i)) :
    IsClosed {p : Point × Point | ∀ i, allowed π (exprAt i) valid M p.1 (rows i p.2)} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => (closed_graph π (exprAt i) valid M hπ).preimage
    (continuous_fst.prodMk ((hr i).comp continuous_snd))

end
end RR.Laws

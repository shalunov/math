import MBV.FixedFrame

/-! Degrees visible from an assigned root in the radius-two argument. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P W : Type u} [Preorder P]
local notation "B" => PosetRO P

private theorem reverse_on {c d : B} {X A H : BooleanSimpleGraph B W} {x v : W}
    (h : ReverseNeighbors c X H x v) (hd : d ≤ c)
    (he : ∀ y, d ⊓ X.bit x y ≤ A.bit x y) : ReverseNeighbors d A H x v := by
  obtain ⟨g,ht,hi,hu⟩ := h
  refine ⟨g,?_,?_,?_⟩
  · intro y
    apply (le_inf inf_le_left ((inf_le_inf hd le_rfl).trans (ht y))).trans
    rw [inf_iSup_eq]
    apply iSup_mono
    intro z
    exact le_inf (inf_le_right.trans inf_le_left) ((inf_le_inf le_rfl inf_le_right).trans (he z))
  · intro y y' z ne
    exact bot_unique ((inf_le_inf (inf_le_inf hd le_rfl) le_rfl).trans (hi y y' z ne).le)
  · intro y z z' ne
    exact bot_unique ((inf_le_inf (inf_le_inf hd le_rfl) le_rfl).trans (hu y z z' ne).le)

theorem ValMapAt.shrink {X H : BooleanSimpleGraph B W} {f : W → W → B} {c d : B}
    (hf : ValMapAt c X H f) (hd : d ≤ c) : ValMapAt d X H f :=
  ⟨hf.1.restrict_guest hd (fun _ _ => rfl),
    fun x v => reverse_on (hf.2 x v) (inf_le_inf hd le_rfl) (fun _ => inf_le_right)⟩

variable {ρ : Cardinal.{u}}
local notation "V" => DeltaCount.Stage ρ

/-- On a piece fixing the root, one child and its chosen degree, that
child occurs in the host's short list and has precisely the chosen degree.
Both tests concern the ambient neighborhood in H. -/
theorem seen_on_assignment {b : V → Cardinal.{u}} {a : DegreeChoices P ρ}
    {X H : BooleanSimpleGraph B V} (R : StarRead b a X) {c : B} {f : V → V → B}
    (hf : ValMapAt c X H f) {v z : V} {i : Index ρ} {k : V}
    (hv : c ≤ f R.root v) (hz : c ≤ f (R.arm i) z) (hk : c ≤ a.pick i k) :
    c ≤ (⨆ r, (ports (H.bit v) (Index ρ)).atSlot r z) ⊓
      (lowerDegree (H.bit z) (DeltaCount.Stage (b k)) ⊓
       upperDegree (H.bit z) (DeltaCount.Stage (b k))) := by
  classical
  rw [(ports (H.bit v) (Index ρ)).exactList]
  refine le_inf (le_inf ?_ ?_) ?_
  · exact (le_inf le_rfl hv).trans ((hf.2 R.root v).upper
      (R.bound.trans_eq (mk_ord_toType _).symm))
  · exact (le_inf le_rfl hz).trans (hf.1.neighbor hv (R.edge i) z)
  by_cases hc : c ≤ ⊥
  · exact hc.trans bot_le
  -- Below c keep every edge as given. Outside c retain only the edges
  -- already forced on c, so the private leaves are unconditional.
  let mask (u : B) := if c ≤ u then (⊤ : B) else c ⊓ u
  let A : BooleanSimpleGraph B V :=
    ⟨fun x y => mask (X.bit x y),fun x y => congrArg mask (X.symm x y),
      fun x => by rw [X.loopless]; simp only [mask,ite_eq_right hc,inf_bot_eq]⟩
  have he (x y : V) : c ⊓ X.bit x y = c ⊓ A.bit x y := by
    change c ⊓ X.bit x y = c ⊓ mask (X.bit x y)
    unfold mask
    split
    · rename_i h
      rw [inf_eq_left.mpr h,inf_top_eq]
    · rw [inf_left_idem]
  apply le_inf
  · obtain ⟨e,hi,ha⟩ := R.leaves i k
    apply (hf.1.restrict_guest le_rfl he).lower hz hi
    intro x
    exact ite_eq_left (hk.trans (ha x))
  · have short : {y | A.bit (R.arm i) y ≠ ⊥} ⊆
        {y | a.pick i k ⊓ X.bit (R.arm i) y ≠ ⊥} := by
      intro y hy hzero
      have h0 : c ⊓ X.bit (R.arm i) y ≤ ⊥ := (inf_le_inf hk le_rfl).trans_eq hzero
      apply hy
      change mask (X.bit (R.arm i) y) = ⊥
      have hn : ¬c ≤ X.bit (R.arm i) y := fun h => hc ((le_inf le_rfl h).trans h0)
      exact (ite_eq_right hn).trans (bot_unique h0)
    have hr : ReverseNeighbors c A H (R.arm i) z :=
      reverse_on (hf.2 (R.arm i) z) (le_inf le_rfl hz)
        (fun y => (he (R.arm i) y).le.trans inf_le_right)
    exact hr.upper (((mk_le_mk_of_subset short).trans (R.short i k)).trans_eq
      (mk_ord_toType _).symm)

#check ValMapAt.shrink
#check seen_on_assignment
#print axioms reverse_on
#print axioms ValMapAt.shrink
#print axioms seen_on_assignment
end MixedBV
end

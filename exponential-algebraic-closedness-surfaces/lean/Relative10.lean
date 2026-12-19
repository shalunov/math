module
public import Factor10
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Path
variable {n k r : ℕ} {V : Set (Point n)} {A : Rows k n} {R : Point n → Prop}
  {f : (Coord n → ℂ) → ℂ}

/-- Inverse character substitution with all frozen coordinates absorbed in b. -/
def restore (B : Rows n r) (b : Vec n) (p : Point r) : Point n :=
  (b + addMap B p.1,expo b * monMap B p.2)

theorem restore_graph (B : Rows n r) (b : Vec n) (z : Vec r) :
    restore B b (graph z) = graph (b + addMap B z) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change Complex.exp (b i) * chi (B i) (expo z) = Complex.exp (b i + lin (B i) z)
  rw [chi_expo, Complex.exp_add]

/-- A surviving factor at the given base graph point. No exponential
intersection of the factor is included. -/
def Factor (V : Set (Point n)) (A : Rows k n) (f : (Coord n → ℂ) → ℂ) (u : Vec k) :=
  ∃ r, 0 < r ∧ r ≤ n-k ∧ ∃ W : Set (Point r),
    ClosedG W ∧ Irred W ∧ Fold W ∧ AddDim W 1 ∧ (2 ≤ r → Free W) ∧
    ∃ (B : Rows n r) (b : Vec n) (g : (Coord r → ℂ) → ℂ),
      Principal W (fun p => restore B b p ∈ above V A (graph u) ∧
        f (coords (restore B b p)) ≠ 0) g

/-- Algebraic specialization still needed from lines 647–690. -/
def Specializes (V : Set (Point n)) (A : Rows k n) (f : (Coord n → ℂ) → ℂ) :=
  ∃ g, Principal (imageClosure V A) (fun p => ∀ u, p = graph u → Factor V A f u) g

theorem select_factor (ax : RowsAx) (sg : PeriodSigns) (charts : ChartInput)
    {W : Set (Point r)} (hr : 0 < r) (hc : ClosedG W) (hi : Irred W)
    (hd : Fold W) (he : AddDim W 1) (hf : 2 ≤ r → Free W)
    {Q : Point r → Prop} {g : (Coord r → ℂ) → ℂ}
    (hp : Principal W Q g) : Served W Q := by
  by_cases h : 2 ≤ r
  · exact requested ax sg charts h ⟨hc,hi,hf h,factor_rotund hc hi (hf h) hd he⟩ hd he hp
  obtain rfl : r = 1 := by omega
  exact one_request hc hi hd he hp

theorem factor_lift (ax : RowsAx) (sg : PeriodSigns) (charts : ChartInput)
    (hp : Principal V R f) {u : Vec k} (h : Factor V A f u) : Served (above V A (graph u)) R := by
  obtain ⟨r,hr,_,W,hc,hi,hd,he,hf,B,b,g,hg⟩ := h
  obtain ⟨z,_,hz,hn⟩ := select_factor ax sg charts hr hc hi hd he hf hg
  rw [restore_graph] at hz hn
  exact ⟨_,hz,hp.2.2 _ hz.1 hn⟩

theorem relative (ax : RowsAx) (sg : PeriodSigns) (charts : ChartInput)
    (hp : Principal V R f) (hk : 0 < k) (hv : Hyp (imageClosure V A))
    (hd : Fold (imageClosure V A)) (he : AddDim (imageClosure V A) 1)
    (hs : Specializes V A f) : Served V R := by
  obtain ⟨g,hg⟩ := hs
  obtain ⟨u,_,hu⟩ := select_factor ax sg charts hk hv.1 hv.2.1 hd he (fun _ => hv.2.2.1) hg
  obtain ⟨x,hx,hR⟩ := factor_lift ax sg charts hp (hu u rfl)
  exact ⟨x,hx.1,hR⟩
end EAC.ResultI.Count.HP.Path
end

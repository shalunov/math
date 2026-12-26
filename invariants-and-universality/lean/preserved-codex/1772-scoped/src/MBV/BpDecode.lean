import MBV.BpPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
namespace Bip
variable {I : Type u} {b : I → Cardinal.{u}}
local notation "S" => DeltaCount.Stage

theorem assigned_degree {X H : BooleanSimpleGraph B V} {f : V → V → B}
    {d : B} {x v : V} {t : Cardinal.{u}} (hf : ValMapAt d X H f) (hv : d ≤ f x v)
    (small : #{y | X.bit x y ≠ ⊥} ≤ t)
    (fill : ∃ e : S t ↪ V, ∀ y, X.bit x (e y) = ⊤) :
    d ≤ degreeAt (H.bit v) t := by
  obtain ⟨e,h⟩ := fill
  exact le_inf (hf.1.lower hv e.injective h)
    ((le_inf le_rfl hv).trans ((hf.2 x v).upper (small.trans_eq (mk_ord_toType _).symm)))

theorem assigned_walk {G : ∀ i, BooleanSimpleGraph B (S (b i))}
    {X H : BooleanSimpleGraph B V} {f : V → V → B} {d : B} {v a c : V}
    (R : BipBlockRead b G X) (i : I) (hf : ValMapAt d X H f)
    (hv : d ≤ f R.root v) (ha : d ≤ f (R.a i) a) (hc : d ≤ f (R.c i) c) :
    d ≤ ⨆ s : S (b i) × S (b i), pathSlot H v s (a,c) := by
  let W := S (b i)
  have hv' : d ≤ upperDegree (H.bit v) W :=
    (le_inf le_rfl hv).trans ((hf.2 R.root v).upper ((R.rootSmall i).trans_eq (mk_ord_toType _).symm))
  have ha' := assigned_degree hf ha (R.aSmall i) (R.aFill i)
  have hc' := assigned_degree hf hc (R.cSmall i) (R.cFill i)
  have one : d ≤ ⨆ j, (ports (H.bit v) W).atSlot j a := by
    rw [(ports (H.bit v) W).exactList]
    exact le_inf hv' ((le_inf le_rfl ha).trans (hf.1.neighbor hv (R.first i) a))
  have two : d ≤ ⨆ j, (ports (H.bit a) W).atSlot j c := by
    rw [(ports (H.bit a) W).exactList]
    exact le_inf (ha'.trans inf_le_right) ((le_inf le_rfl hc).trans (hf.1.neighbor ha (R.second i) c))
  apply (le_inf (le_inf one two) (le_inf ha' hc')).trans
  rw [iSup_inf_eq,iSup_inf_eq]
  refine iSup_le fun r => ?_
  rw [inf_iSup_eq,iSup_inf_eq]
  exact iSup_le fun s => le_iSup_of_le (r,s) le_rfl

/-- Fix the receiving graph, root image, and coordinate first. Each
possible anchor walk contributes a block on the square of its union. -/
theorem coordinate (b : I → Cardinal.{u}) (i : I) (hi : ℵ₀ ≤ b i)
    (H : BooleanSimpleGraph B V) (v : V) :
    ∃ D : BooleanSimpleGraph B (S (b i)),
      ∀ (G : ∀ j, BooleanSimpleGraph B (S (b j))) (X : BooleanSimpleGraph B V)
        (R : BipBlockRead b G X) (p : P) (f : V → V → B), ValMapAt (condition p) X H f →
      condition p ≤ f R.root v → ∃ g, MapAt (condition p) (G i) D g := by
  let W := S (b i)
  have size : #(W × W) ≤ #W := by
    simp only [mk_prod,Cardinal.lift_id,show #W = b i from mk_ord_toType _,Cardinal.mul_eq_self hi,
      le_refl]
  choose t chart using fun s : W × W => square_chart hi H v s
  obtain ⟨D,blocks⟩ := blocks_on_stage (hi.trans_eq (mk_ord_toType _).symm) size
    (fun s => (t s).traceGraph (pairGraph H))
  refine ⟨D,?_⟩
  intro G X R p f hf hv
  apply map_on_dense
  intro q hq
  obtain ⟨r,hr,a,ha⟩ := condition_choose ((condition_mono hq).trans (hf.1.total (R.a i)))
  obtain ⟨u,hu,c,hc⟩ := condition_choose
    ((condition_mono (hr.trans hq)).trans (hf.1.total (R.c i)))
  have up := condition_mono (hu.trans (hr.trans hq))
  have ua := (condition_mono hu).trans ha
  obtain ⟨w,hw,s,hs⟩ := condition_choose (assigned_walk R i (hf.shrink up) (up.trans hv) ua hc)
  have le := condition_mono hw
  obtain ⟨g,hg⟩ := read_square R i (hf.shrink (le.trans up)).1 (le.trans ua) (le.trans hc)
    s hs (t s) (chart s)
  exact ⟨w,hw.trans (hu.trans hr),blocks s (G i) _ g hg⟩

#print axioms assigned_degree
#print axioms assigned_walk
#print axioms coordinate
end Bip
end MixedBV
end

module
public import EvalUnaryLabelsExact
public import UnequalAxesObstructionExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Cardinal Set
open MissingColors UnequalAxes
noncomputable section

theorem two_label_singular_omission {X Y : Type} {k : Cardinal.{0}} (hk : k.IsSingular)
    (hX : k.ord.cof < #X) (hY : k.ord.cof < #Y) (e : Label k → Label k → Label k) :
    ∃ G : X → Y → Label k, ¬∃ p : X → Label k, ∃ q : Y → Label k, ∀ x y, G x y = e (p x) (q y) := by
  obtain ⟨w,hw⟩ := two_axes_both_above_mu_unbounded hk hX hY
  let axes : Bool → Type := fun b => if b then Y else X
  let pi (b : Bool) (z : X × Y) : axes b := by
    cases b
    · exact z.1
    · exact z.2
  have h : ¬ ProjectionBounded pi (fun z => w z.1 z.2) := by
    rintro ⟨r,hr⟩
    obtain ⟨x,y,hxy⟩ := hw (r false) (r true)
    obtain ⟨b,hb⟩ := hr (x,y)
    cases b
    · exact hxy.not_ge (hb.trans (le_max_left _ _))
    · exact hxy.not_ge (hb.trans (le_max_right _ _))
  obtain ⟨A,hA⟩ := decoder_omits_target hk h (fun p => e (p false) (p true))
  refine ⟨fun x y => A (x,y),?_⟩
  rintro ⟨p,q,hpq⟩
  apply hA
  let l (b : Bool) : axes b → Label k := by
    cases b
    · exact p
    · exact q
  exact ⟨l,fun z => (hpq z.1 z.2).symm⟩

theorem eval_regular_of_bare_reader {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    {e : EvalCube δ → EvalCube δ → EvalCube δ} (he : FullValueReader e) :
    ((2 : Cardinal.{0}) ^ δ).IsRegular := by
  let k : Cardinal.{0} := 2 ^ δ
  refine Cardinal.IsRegular.of_not_isSingular (hδ.trans (Cardinal.cantor δ).le) ?_
  intro hk
  have hk' : k.ord.cof < #(EvalCube δ) := hk.cof_ord_lt.trans_eq (evalCube_card δ).symm
  obtain ⟨a⟩ := Cardinal.eq.mp ((evalCube_card δ).trans (label_card k).symm)
  obtain ⟨G,hG⟩ := two_label_singular_omission hk hk' hk'
    (fun x y => a (e (a.symm x) (a.symm y)))
  obtain ⟨p,q,hpq⟩ := he (fun x y => a.symm (G x y))
  apply hG
  refine ⟨a ∘ p,a ∘ q,fun x y => ?_⟩
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rw [← hpq,Equiv.apply_symm_apply]

end
end InvariantsUniversality.RankPacking

#print axioms InvariantsUniversality.RankPacking.eval_regular_of_bare_reader

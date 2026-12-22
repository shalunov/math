module
public import WeightedMultiplicityBound16
public import Mathlib.Analysis.Real.Cardinality
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open EAC.ResultI EAC.ResultI.Count.HP EAC.ResultI.Count.HP.Local
def codedFibres {p n:ℕ}(R:Space p→Space n→Prop):Prop:=
  ∀{X:Type}{U:Set (X→ℂ)}{q:X→Space p}{v:X→Space n},Tuple U q→Tuple U v→Pred U fun x=>R (q x) (v x)
theorem point_count {p n:ℕ}{R:Space p→Space n→Prop}(fmt:codedFibres R):
    ∃B:ℕ,∀q,IsDiscrete {x|R q x}→Size (R q) B:=by
  classical
  let S:=fun i (q:Space p)(t:ℝ)=>∃x:Space n,R q x ∧ x i=t
  have de(i:Fin n):Binary (S i):=by
    intro X U q t hq ht
    apply exV (fun a x=>R (q a) x ∧ x i=t a)
    exact (fmt (fun j=>wc (hq j) _) (read_tuple _ _)).conj (Local.eq ((read_tuple _ _) i) (wc ht _))
  choose K hk using fun i=>Path.native_unary (de i)
  refine ⟨∏i,K i,?_⟩
  intro q disc A inc
  have ct:Set.Countable {x|R q x}:=(HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete disc
  have ti (i:Fin n):interior {t|S i q t}=∅:=by
    have cc:Set.Countable {t|S i q t}:=ct.image (fun a:Space n=>a i)
    apply Set.eq_empty_iff_forall_notMem.mpr;intro z hz
    obtain ⟨a,b,inr,sub⟩:=mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hz)
    exact (not_le.mpr (inr.1.trans inr.2)) (Cardinal.Real.Ioo_countable_iff.mp (cc.mono sub))
  let c (i:Fin n):Finset ℝ:=A.image fun a=>a i
  have ci(i): (c i).card≤K i:=hk i q (ti i) _ (by intro x hx;obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx;exact ⟨y,inc _ hy,rfl⟩)
  let f (v:A)(i:Fin n):c i:=⟨v.val i,Finset.mem_image.mpr ⟨_,v.property,rfl⟩⟩
  have inj:Function.Injective f:=by intro x y eq;apply Subtype.ext;funext i;exact congrArg Subtype.val (congrFun eq i)
  have h:=Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_pi] at h
  exact h.trans (Finset.prod_le_prod' (fun i _=>by simpa using ci i))
end EACJensen16
end

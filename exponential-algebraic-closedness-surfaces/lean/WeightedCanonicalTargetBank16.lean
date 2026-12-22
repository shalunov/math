module
public import WeightedRootBankIncidence16
@[expose] public section
noncomputable section
open Filter Metric Set Topology MeasureTheory MeromorphicOn
open scoped Classical ENNReal
namespace EACJensen16
/-- Make a single finite *ambient* bank from all positive charge discs. Local
injections are derived from the physical graph's free-coordinate read. Multiple
normalized branches with the same ambient value may contribute to total wt;
an individual local multiplicity only needs to be bounded by this total. -/
def joint_count {l:ℕ}(N:ℕ)(d:Fin l→ℕ)(r:Fin l→Bool):Prop:=N≤∑j,if r j then d j else 0
theorem canonical_target_bank {X:Type}{g:ℕ}(f:Fin g→ℂ→ℂ)(r:Fin g→ℝ)(N:ℕ)
    (many:∀i,(N:ℤ)≤∑ᶠs,divisor (f i) (closedBall 0 (r i)) s)
    (φ:Fin g→ℂ→X)(free:Fin g→X→ℂ)(wt:X→ℕ)(good:Fin g→X→Prop)
    (local_read:∀i s,s∈(divisor (f i) (closedBall 0 (r i))).support→
        free i (φ i s)=s ∧good i (φ i s) ∧divisor (f i) (closedBall 0 (r i)) s≤(wt (φ i s):ℤ)):
    ∃l:ℕ,∃y:Fin l→X,Function.Injective y ∧(∀j,∃i s,s∈(divisor (f i) (closedBall 0 (r i))).support ∧φ i s=y j) ∧
      ∃inc:Fin g→Fin l→Bool,(∀i,joint_count N (wt ∘ y) (inc i)) ∧∀i j,inc i j=true→good i (y j):=by
  classical
  let Z(i:Fin g):=(divisor (f i) (closedBall 0 (r i))).support
  have finite(i:Fin g):(Z i).Finite:=(divisor (f i) _).finiteSupport (isCompact_closedBall ..)
  letI fi(i:Fin g):Fintype (Z i):=(finite i).fintype
  let π:(Σi:Fin g,Z i)→X:=fun p=>φ p.1 p.2.val
  let S:=Finset.univ.image π
  let l:=Fintype.card ↥S
  let ix:Fin l≃↥S:=(Fintype.equivFin ↥S).symm
  let y(j:Fin l):X:=(ix j).val
  have recorded(j:Fin l):∃i s,s∈Z i ∧φ i s=y j:=by
    obtain ⟨⟨i,s⟩,_,b⟩:=Finset.mem_image.mp (ix j).property
    exact ⟨i,s.val,s.property,b⟩
  let idx(i:Fin g)(s:Z i):Fin l:=ix.symm ⟨π ⟨i,s⟩,Finset.mem_image.mpr ⟨⟨i,s⟩,Finset.mem_univ _,rfl⟩⟩
  have eval(i:Fin g)(s:Z i):y (idx i s)=φ i s.val:=by dsimp only [idx,y];rw [ix.apply_symm_apply]
  let inc(i:Fin g)(j:Fin l):Bool:=decide (∃s:Z i,idx i s=j)
  refine ⟨l,y,Subtype.val_injective.comp ix.injective,recorded,inc,?_,?_⟩
  · intro i;apply from_counted_disc (f i) (r i) N (wt ∘ y) (inc i) (many i)
    refine ⟨idx i,?_,?_⟩
    · intro a b e;apply Subtype.ext
      have same:=congrArg y e;rw [eval,eval] at same
      rw [←(local_read i _ a.property).1,←(local_read i _ b.property).1,same]
    · intro s;refine ⟨decide_eq_true ⟨s,rfl⟩,?_⟩
      change _≤(wt (y (idx i s)):ℤ);rw [eval];exact (local_read i _ s.property).2.2
  · intro i j h;obtain ⟨s,rfl⟩:=of_decide_eq_true h;rw [eval];exact (local_read i _ s.property).2.1
end EACJensen16
end

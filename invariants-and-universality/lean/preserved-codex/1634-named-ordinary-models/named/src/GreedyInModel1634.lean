import CountableColumns1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {K E A D V : ZFSet.{u}} (U : Space M)

def GreedyFree (E A i : ZFSet.{u}) := ¬ ∃ j ∈ i, j ∈ A ∧ pair i j ∈ E
def GreedyPrefix (K E A i : ZFSet.{u}) :=
  ∀ j ∈ K, j ∈ i ∨ j = i → (j ∈ A ↔ GreedyFree E A j)

theorem available_congr {i : ZFSet.{u}} (h : ∀ j ∈ i, j ∈ A ↔ j ∈ D) :
    GreedyFree E A i ↔ GreedyFree E D i :=
  not_congr ⟨fun ⟨j,l,m,p⟩ => ⟨j,l,(h j l).mp m,p⟩,fun ⟨j,l,m,p⟩ => ⟨j,l,(h j l).mpr m,p⟩⟩

theorem prefix_agreement (o : OrdinalSet K) {i} (k : i ∈ K) (h : GreedyPrefix K E A i)
    (t : ∀ j ∈ i, j ∈ D ↔ GreedyFree E D j) : ∀ j ∈ i, j ∈ A ↔ j ∈ D := by
  apply byOrdinal (C := fun j => j ∈ A ↔ j ∈ D) (o.sub k)
  intro j a ih
  exact (h j (o.1 _ k _ a) (.inl a)).trans ((available_congr ih).trans (t j a).symm)

include U in
theorem greedy_in (km : K ∈ M) (o : OrdinalSet K) (em : E ∈ M) :
    ∃ D ∈ M, ∀ i ∈ K, i ∈ D ↔ GreedyFree E D i := by
  let D := ZFSet.sep (fun i => ∃ A ∈ M, GreedyPrefix K E A i ∧ i ∈ A) K
  have t := two km em
  have dm : D ∈ M := coded U km t (by unfold GreedyPrefix GreedyFree; uniform_def U t)
  refine ⟨D,dm,byOrdinal (C := fun i => i ∈ D ↔ GreedyFree E D i) o ?_⟩
  intro i k ih
  constructor
  · intro p
    obtain ⟨_,A,_,h,r⟩ := mem_sep.mp p
    exact (available_congr (prefix_agreement o k h ih)).mp ((h i k (.inr rfl)).mp r)
  intro p
  let A := insert i D
  have am : A ∈ M := insert_in U (U.down km k) dm
  have old (j) (u : j ∈ i) : j ∈ A ↔ j ∈ D := by
    rw [show j ∈ A ↔ _ from mem_insert_iff]
    exact or_iff_right (fun e => mem_irrefl i (e ▸ u))
  refine mem_sep.mpr ⟨k,A,am,?_,mem_insert _ _⟩
  intro j _ l
  rcases l with a | rfl
  · exact (old j a).trans ((ih j a).trans (available_congr
      (fun z b => (old z (o.2.1 _ k _ a _ b)).symm)))
  exact iff_of_true (mem_insert _ _) ((available_congr old).mpr p)

variable (Z : TransitiveZFC M)
include Z in
theorem model_separated (vm : V ∈ M) (em : E ∈ M)
    (refl : ∀ x ∈ V, pair x x ∈ E)
    (symm : ∀ x ∈ V, ∀ y ∈ V, pair x y ∈ E → pair y x ∈ E) :
    ∃ D ∈ M, SeparatedSet V E D ∧ ∀ x ∈ V, ∃ y ∈ D, pair x y ∈ E := by
  obtain ⟨K,km,o,F,fm,f⟩ := Z.choice vm
  have u := Z.toSpace
  let T := relation K K (fun i j => ∃ x ∈ V, ∃ y ∈ V,
    pair x i ∈ F ∧ pair y j ∈ F ∧ pair x y ∈ E)
  have a := (two em fm).cons vm
  have t := (a.cons km).cons km
  have tm : T ∈ M := relation_mem u km km a (by space_def u t)
  obtain ⟨A,m,r⟩ := greedy_in u km o tm
  let D := ZFSet.sep (fun x => ∃ i ∈ K, pair x i ∈ F ∧ i ∈ A) V
  have b := (two fm m).cons km
  have dm : D ∈ M := coded u vm b (by space_def u b; exact input.up)
  have free {x y i j} (p : x ∈ V) (q : y ∈ V) (e : pair x y ∈ E) (v : i ∈ K)
      (w : j ∈ K) (l : pair x i ∈ F) (h : pair y j ∈ F) (s : i ∈ A) (d : j ∈ A) : j ∉ i :=
    fun k => (r i v).mp s ⟨j,k,d,rel_mem.mpr ⟨v,w,x,p,y,q,l,h,e⟩⟩
  refine ⟨D,dm,⟨fun _ x => (mem_sep.mp x).1,?_⟩,?_⟩
  · intro x p y q e
    obtain ⟨p,i,v,l,s⟩ := mem_sep.mp p
    obtain ⟨q,j,w,h,d⟩ := mem_sep.mp q
    rcases o.2.2 _ v _ w with k|k|k
    · exact (free q p (symm x p y q e) w v h l d s k).elim
    · exact f.2 _ _ _ (k ▸ l) h
    exact (free p q e v w l h s d k).elim
  intro x p
  obtain ⟨i,l,_⟩ := f.1.2 x p
  have k := (pair_mem_prod.mp (f.1.1 l)).2
  by_cases s : i ∈ A
  · exact ⟨_,mem_sep.mpr ⟨p,i,k,l,s⟩,refl x p⟩
  obtain ⟨j,_,d,e⟩ := Classical.byContradiction (p := ∃ j ∈ i, j ∈ A ∧ pair i j ∈ T)
    (fun h => s ((r i k).mpr h))
  obtain ⟨_,w,_,_,y,q,l',h,b⟩ := rel_mem.mp e
  exact ⟨_,mem_sep.mpr ⟨q,j,w,h,d⟩,f.2 _ _ _ l' l ▸ b⟩

end IU1634.Internal

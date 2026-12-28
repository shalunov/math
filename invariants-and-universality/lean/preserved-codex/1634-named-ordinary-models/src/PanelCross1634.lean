import PanelUnion1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {T U : GPanel C}

def FixedEdge (T U : GPanel C) (K z : ZFSet.{u}) :=
  (K ∈ T.d ∧ z ∈ T.d) ∨ (K ∈ U.d ∧ z ∈ U.d)

theorem Painted.symm (m : Painted T U i x z) : Painted U T i x z := Or.symm m

include B s in
theorem Coherent.copy (h : Coherent T U) (m : Painted T U i x z)
    (id : i ∈ T.D) (zd : z ∈ T.d) : Paint T.r i x z := by
  rcases m with m|m
  · exact m
  rcases T.marked _ id _ zd with n|⟨y,g⟩
  · exact (h.clearR _ _ _ m n).elim
  have k := Stamped.source s.inject ((U.view.admits B s m).paint).2.2.1
    ((T.view.admits B s g).paint).2.2.1
  exact k.symm ▸ g

include B s in
theorem Coherent.together (h : Coherent T U) (m : Painted T U i x K) (n : Painted T U i y z)
    (f : FixedEdge T U K z) :
    (Paint T.r i x K ∧ Paint T.r i y z) ∨ (Paint U.r i x K ∧ Paint U.r i y z) := by
  have a {T U : GPanel C} (h : Coherent T U) (m : Painted T U i x K) (n : Painted T U i y z)
      (d : K ∈ T.d ∧ z ∈ T.d) :
      (Paint T.r i x K ∧ Paint T.r i y z) ∨ (Paint U.r i x K ∧ Paint U.r i y z) := by
    by_cases k : i ∈ T.D
    · exact .inl ⟨h.copy B s m k d.1,h.copy B s n k d.2⟩
    exact .inr ⟨Or.resolve_left m (fun l => k (T.image B s l).1),
      Or.resolve_left n (fun l => k (T.image B s l).1)⟩
  exact f.elim (a h m n) (fun t => Or.symm (a h.symm m.symm n.symm t))

include B s in
theorem free_entry (h : Overlap T U p) (m : Painted T U i x K) (n : Painted T U j y K)
    (a : InThin M p i z) (b : InThin M p j z) (ne : i ≠ j) : FixedEdge T U K z := by
  have k := h.narrow i (m.where_at B s).1 j (n.where_at B s).1 ne z a b
  have y {T : GPanel C} {x y} (l : pair p T.base ∈ P.locked.orderCode)
      (u : Paint T.r i x K) (w : Paint T.r j y K) : K ∈ T.d ∧ z ∈ T.d :=
    ⟨(T.image B s u).2.1,T.points _ _ (T.form.meet_point B l (T.image B s u).1
      (T.image B s w).1 ne a b)⟩
  rcases m with m|m <;> rcases n with n|n
  · exact .inl (y h.left m n)
  · exact (mem_union.mp k).imp (fun t => ⟨(T.image B s m).2.1,t⟩)
      (fun t => ⟨(U.image B s n).2.1,t⟩)
  · exact (mem_union.mp k).imp (fun t => ⟨(T.image B s n).2.1,t⟩)
      (fun t => ⟨(U.image B s m).2.1,t⟩)
  exact .inr (y h.right m n)

include B v s in
theorem free_column (h : Overlap T U p) (k : GView C p d e r) (f : ¬ FixedEdge T U K z) :
    Solo (Crop M {K} (GPool T U)) r K z := by
  intro i x y j x' y' m n l u
  have t := Paint.crop B (i := i) (x := x) (z := K) (K := ({K} : ZFSet)) (pool_support B v T U) v.second.1
  exact Classical.byContradiction (fun ne => f (free_entry B s h (pool_paint.mp (t.mp m).1)
    (pool_paint.mp ((Paint.crop B (pool_support B v T U) v.second.1).mp l).1)
    ((k.admits B s n).paint).2.2.2.1 ((k.admits B s u).paint).2.2.2.1 ne))
end IU1634.Internal

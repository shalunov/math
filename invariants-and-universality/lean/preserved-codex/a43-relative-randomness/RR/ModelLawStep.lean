import RR.ModelOvertCut
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

variable {B C : Bi M} {b d : N M}

theorem allocation (b d g : N M) :
    S (plus (plus b d) g) ≤ boost (plus b (plus g (boost d))) := by
  rw [add_assoc,comm d g]
  have h : d ≤ boost d := ll (.inr (next _)) (ll (.inr (next _)) (.inr (next _)))
  exact ll (monoS (monoR _ (monoR g h))) (ll (.inr (next _)) (.inr (next _)))

/-- Directed comparison for two arbitrary internally definable tape
fields. The thresholds are shared across the record. Each child is
charged once, with the sum divided by D.m, for every increasing open
test on the output. No cylinder hypothesis on the fields. -/
theorem update_discrepancy (ad : AD M) (D : Moves M) (c : Coins D.m) (q : Op M)
    (e : D.m = pow d) (u : BiD B) (v : BiD C) (f : Inside a)
    (w : ∀ i, i < eight D.m → Discrepancy (B (D.T i x)) (C (D.T i x)) b (a i)) :
    Discrepancy (update D c q B x) (update D c q C x)
      (plus b d) (sigma (eight D.m) a) := by
  intro Z r z o g
  let L := plus (plus b d) g
  let H := plus b (plus g (boost d))
  let n := eight D.m
  let t := five D.m
  have s : n = pow (boost d) := by rw [show n = eight D.m from rfl,e,eight_pow];rfl
  have p : Reading.MapD (update D c q B x) :=
    fun y => imageD (updateD D c q) u (RV.const _) y
  obtain ⟨k,h⟩ := finite_cut ad p r z o (S L)
  obtain ⟨j,y,F,G,l,J⟩ := paired_wide ad c (childD D q u x) (childD D q v x)
    n t k (boost H) H
  let T := fun a => Z (trim k a)
  have tr : Region M T := fun a => r (trimD (Num.const _) a)
  have ti : Inc T := fun _ _ h => z _ _ (trim_inc _ h)
  let m := Grid.blockDepth c y n
  let R := fun a => T (finiteStream c y F n t a)
  let S' := fun a => T (finiteStream c y G n t a)
  have ar : Region M R := fun a => tr (finiteD c y J.1 n t a)
  have br : Region M S' := fun a => tr (finiteD c y J.2.1 n t a)
  refine ⟨m,R,S',ar,finite_test _ _ J.1 _ _ _,br,finite_test _ _ J.2.1 _ _ _,?_,?_,?_⟩
  · obtain ⟨E,bound,exact'⟩ := J.2.2.2
    have thin : Thin (OpenAt E (boost H)) (S L) :=
      cheaper (b:=S L) (t:=boost H) ⟨_,bound,fun _ => id⟩ (allocation b d g)
    apply (h.either thin).sub
    intro a e
    by_cases v : OpenAt E (boost H) a
    · exact .inr v
    refine .inl ⟨e.1,fun t => e.2 ?_⟩
    exact (congrArg Z (trim_eq (exact' a v).1)).mp t
  · obtain ⟨E,bound,exact'⟩ := J.2.2.2
    have thin : Thin (OpenAt E (boost H)) L :=
      cheaper (b:=L) (t:=boost H) ⟨_,bound,fun _ => id⟩
        (ll (.inr (next _)) (allocation b d g))
    apply thin.sub
    intro a e
    apply Classical.byContradiction; intro h
    apply e.2
    apply z _ _ (trim_le k _)
    exact (congrArg Z (trim_eq (exact' a h).2)).mpr e.1
  exact paired_debit q c y f e s l J tr ti (refl _) w

end Shift
end Lottery
end Listing
end RR.Internal

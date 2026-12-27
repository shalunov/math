import TernaryHost1636

/-! Additivity on each axis promotes equality on the retained basis
to equality on all locally typed names. -/
noncomputable section
namespace IU.Model1636.Hosts.Ternary
open Steps IU1632 IU1633 IU1645 Section
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A}
  {G H D : GroupName A lam} {f g : Point A → Point A}

open Binary (Hom local_laws)
variable {r : V → RealName A} {hr : Bijection r}
theorem hom_zero (hf : Hom G (out hr) q f) (hl : G.Laws q) :
    q ≤ (f G.unit).agree (out hr).unit := by
  have he := Test.trans (rev (hf.congr _ _ (hl.mul_mem _ le_rfl _ _ hl.unit_mem hl.unit_mem)
    hl.unit_mem (hl.left _ le_rfl _ hl.unit_mem))) (hf.mul _ _ hl.unit_mem hl.unit_mem)
  have hm := read_eq r he
  rw [out_mul,mask_add] at hm
  apply (matchY hr (hf.mem _ hl.unit_mem) (typed_write hr _ _)).mpr
  rw [read_write,mask_zero]
  exact add_left_cancel (hm.symm.trans (add_zero _).symm)

theorem on_word (h : Elementary G p) (hq : q ≤ p)
    (hf : Hom G (out hr) q f) (hg : Hom G (out hr) q g)
    (hb : ∀ i, q ≤ fresh h i → q ≤ (f (gen h i).val).agree (g (gen h i).val))
    (u : W V) (hu : Active h q u) : q ≤ (f (sum h u).val).agree (g (sum h u).val) := by
  have step (a b : Section h) (e : q ≤ (f a.val).agree (g a.val))
      (d : q ≤ (f b.val).agree (g b.val)) : q ≤ (f (a+b).val).agree (g (a+b).val) := by
    have mul {k} (hk : Hom G (out hr) q k) :
        q ≤ (k (a+b).val).agree ((out hr).mul (k a.val) (k b.val)) :=
      Test.trans (hk.congr _ _ (hq.trans (a+b).mem)
        (hq.trans (h.ab.1.mul_mem _ le_rfl _ _ a.mem b.mem)) (hq.trans (add_at _ _)))
        (hk.mul _ _ (hq.trans a.mem) (hq.trans b.mem))
    exact Test.trans (mul hf) (Test.trans
      (out_congr hr e d) (rev (mul hg)))
  induction u using span_ind with
  | zero =>
    rw [map_zero,val_zero]
    exact Test.trans (hom_zero hf (local_laws h.ab.1 hq)) (rev (hom_zero hg (local_laws h.ab.1 hq)))
  | step i k u hi hk ih =>
    unfold Active at hu
    rw [supp hi hk] at hu
    have a := hb i (hu _ (Finset.mem_insert_self ..))
    have b := ih (fun j hj => hu _ (Finset.mem_insert_of_mem hj))
    rw [map_add]
    rcases (casesK k).resolve_left hk with rfl|rfl
    · rw [show Finsupp.single i (1:K) = basis i from rfl,sum_basis]
      exact step _ _ a b
    rw [single_two,map_add,sum_basis]
    exact step _ _ (step _ _ a a) b

theorem on_generators (h : Elementary G p) (hq : q ≤ p)
    (hf : ∀ b ≤ q, Hom G (out hr) b f) (hg : ∀ b ≤ q, Hom G (out hr) b g)
    (hb : ∀ b ≤ q, ∀ i, b ≤ fresh h i → b ≤ (f (gen h i).val).agree (g (gen h i).val))
    {x : Point A} (hx : G.has q x) : q ≤ (f x).agree (g x) := by
  refine Semi.Nodes.dense fun b hn bq => ?_
  obtain ⟨c,hc,cb,u,hu⟩ := decompose h hn (bq.trans hq) (bq.trans hx)
  have cq := cb.trans bq
  have cp := cq.trans hq
  have e {k : Point A → Point A} (hk : Hom G (out hr) c k) :
      c ≤ (k x).agree (k (sum h u).val) :=
    hk.congr _ _ (cq.trans hx) (cp.trans (sum h u).mem) hu.atSum
  exact ⟨_,hc,cb,Test.trans (e (hf _ cq)) (Test.trans
    (on_word h cp (hf _ cq) (hg _ cq) (hb _ cq) _ hu.active) (rev (e (hg _ cq))))⟩

end IU.Model1636.Hosts.Ternary

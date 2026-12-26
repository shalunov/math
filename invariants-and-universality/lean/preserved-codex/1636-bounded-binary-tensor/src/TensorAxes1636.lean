import TensorHost1636

/-! Additivity on each axis promotes equality on the retained basis
to equality on all locally typed names. -/
noncomputable section
namespace IU.Model1636.Hosts.Binary
open Steps IU1632 IU1633 IU1645 Section
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A}
  {G H D : GroupName A lam} {f g : Point A → Point A}

structure Hom (G H : GroupName A lam) (q : A) (f : Point A → Point A) : Prop where
  mem : ∀ x, G.has q x → H.has q (f x)
  congr : ∀ x y, G.has q x → G.has q y → q ≤ x.agree y → q ≤ (f x).agree (f y)
  mul : ∀ x y, G.has q x → G.has q y → q ≤ (f (G.mul x y)).agree (H.mul (f x) (f y))

theorem hom_of (hf : G.embedsBy H p f) (hq : q ≤ p) : Hom G H q f :=
  ⟨hf.1 q hq,fun x y hx hy => (hf.2.1 q hq x y hx hy).mp,hf.2.2.1 q hq⟩

theorem Hom.comp (hg : Hom H D q g) (hf : Hom G H q f) (hl : G.Laws q)
    (hm : H.Laws q) : Hom G D q (fun x => g (f x)) := by
  refine ⟨fun _ h => hg.mem _ (hf.mem _ h),fun _ _ hx hy e =>
    hg.congr _ _ (hf.mem _ hx) (hf.mem _ hy) (hf.congr _ _ hx hy e),?_⟩
  intro x y hx hy
  exact Test.trans (hg.congr _ _ (hf.mem _ (hl.mul_mem _ le_rfl _ _ hx hy))
    (hm.mul_mem _ le_rfl _ _ (hf.mem _ hx) (hf.mem _ hy)) (hf.mul x y hx hy))
    (hg.mul _ _ (hf.mem _ hx) (hf.mem _ hy))

theorem local_laws (hg : G.Laws p) (hq : q ≤ p) : G.Laws q where
  ext _ h := hg.ext _ (h.trans hq)
  unit_mem := hq.trans hg.unit_mem
  inv_mem _ h := hg.inv_mem _ (h.trans hq)
  mul_mem _ h := hg.mul_mem _ (h.trans hq)
  inv_congr _ h := hg.inv_congr _ (h.trans hq)
  mul_congr _ h := hg.mul_congr _ (h.trans hq)
  assoc _ h := hg.assoc _ (h.trans hq)
  left _ h := hg.left _ (h.trans hq)
  right _ h := hg.right _ (h.trans hq)
  inverse _ h := hg.inverse _ (h.trans hq)

theorem on_axis {T : Two A} (ht : T.Laws p) (hq : q ≤ p) (i : Fin 2)
    {x : Fin 2 → Point A} (hx : T.typed q x) :
    Hom (T.input i) T.output q (fun y => T.op (Function.update x i y)) := by
  have mem (y : Point A) (hy : (T.input i).has q y) : T.typed q (Function.update x i y) := by
    intro j
    by_cases e : j = i
    · subst j; rwa [Function.update_self]
    rw [Function.update_of_ne e]; exact hx _
  refine ⟨fun _ hy => ht.mem _ hq _ (mem _ hy),?_,?_⟩
  · intro y z hy hz e
    refine ht.congr _ hq _ _ (mem _ hy) (mem _ hz) fun j => ?_
    by_cases h : j = i
    · subst j; rwa [Function.update_self, Function.update_self]
    rw [Function.update_of_ne h,Function.update_of_ne h]
    exact refl _ _
  · intro y z hy hz
    have h := ht.additive _ hq _ (mem y hy) i z hz
    rw [Subsingleton.elim (fun a b : Fin 2 => Classical.propDecidable (a=b)) (inferInstance : DecidableEq (Fin 2))] at h
    simpa only [Function.update_self,Function.update_idem] using h

variable {r : V → RealName A} {hr : Bijection r}
theorem Hom.zero (hf : Hom G (out hr) q f) (hl : G.Laws q) :
    q ≤ (f G.unit).agree (out hr).unit :=
  Test.trans (rev (hf.congr _ _ (hl.mul_mem _ le_rfl _ _ hl.unit_mem hl.unit_mem)
    hl.unit_mem (hl.left _ le_rfl _ hl.unit_mem)))
    (Test.trans (hf.mul _ _ hl.unit_mem hl.unit_mem)
      ((output hr).two _ le_top _ le_top))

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
      ((output hr).ab.1.mul_congr _ le_top _ _ _ _ le_top le_top e d) (rev (mul hg)))
  induction u using span_ind with
  | zero =>
    rw [map_zero,val_zero]
    exact Test.trans (hf.zero (local_laws h.ab.1 hq)) (rev (hg.zero (local_laws h.ab.1 hq)))
  | step i u hi ih =>
    unfold Active at hu
    rw [supp hi] at hu
    rw [map_add,sum_basis]
    exact step _ _ (hb _ (hu i (Finset.mem_insert_self ..)))
      (ih fun j hj => hu _ (Finset.mem_insert_of_mem hj))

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

end IU.Model1636.Hosts.Binary

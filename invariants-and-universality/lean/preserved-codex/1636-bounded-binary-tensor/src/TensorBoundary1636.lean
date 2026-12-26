import TensorBound1636

/-! A checked limit of the bounded result: even a zero tensor with
a single order-three input does not embed on any positive part. -/
noncomputable section
namespace IU.Model1636.Hosts.Binary
open Steps IU1632 IU1633 IU1645 TG Cardinal
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A}
  {G H : GroupName A lam} {T : Two A}

theorem forces_two {f : Point A → Point A} (h : G.Laws p) (hf : G.embedsBy H p f)
    (hh : Elementary H ⊤) (x : Point A) (hx : G.has p x) : p ≤ (G.mul x x).agree G.unit :=
  (hf.2.1 _ le_rfl _ _ (h.mul_mem _ le_rfl _ _ hx hx) h.unit_mem).mpr
    (Test.trans (hf.2.2.1 _ le_rfl _ _ hx hx) (Test.trans
      (hh.two _ le_top _ (hf.1 _ le_rfl _ hx)) (rev hf.2.2.2)))

abbrev Other := ZMod 3 × X
def otherCode : Other ≃ V := Classical.choice (Cardinal.eq.mp (by
  have hx : #X = #V := Cardinal.mk_congr code
  have hv := regular_lam.1.trans_eq (mk_ord_toType lam).symm
  exact le_antisymm (IU1635.prod_bound hv (mk_le_aleph0.trans hv) hx.le)
    (hx.ge.trans (mk_le_of_injective (f := fun x : X => ((0 : ZMod 3),x))
      (fun _ _ e => congrArg Prod.snd e)))))

def other (A : Type) [CompleteBooleanAlgebra A] : Two A where
  input _ := group otherCode
  output := group code
  op _ := point code 0

theorem other_laws (p : A) : (other A).Laws p where
  inputs _ := abelian otherCode _
  out := abelian code _
  mem _ _ _ _ := le_top
  congr _ _ _ _ _ _ _ := refl _ _
  additive b h _ _ _ _ _ := rev ((laws code p).left b h _ le_top)

theorem obstruction (hn : ⊥ < p) (h : Elementary (T.input 0) ⊤) : ¬ (other A).embeds T p := by
  rintro ⟨f,_,hf,_⟩
  let u : Other := (1,0)
  have neq : u+u ≠ 0 := fun e =>
    (show (1 : ZMod 3) + 1 ≠ 0 by decide) (congrArg Prod.fst e)
  have e := forces_two (laws otherCode _) (hf 0) h (point otherCode u) le_top
  have m := (pointAt (e := otherCode) p u).add (pointAt p u)
  exact hn.not_ge ((Test.trans (rev m) e).trans_eq (separated neq))

theorem no_unrestricted (F : Operation A (Fin 2)) {r : V → RealName A} (hr : Bijection r)
    (_hn : ⊥ < p) : ∃ G : TensorName A (Fin 2) lam, G.Laws p ∧
      ∀ q : A, ⊥ < q → q ≤ p → ¬ G.embeds (host F hr) q :=
  ⟨other A,other_laws _,fun _ hq _ => obstruction hq (input A)⟩

end IU.Model1636.Hosts.Binary

import TensorInputs1636
import TensorColumns1636

/-! A single tensor on named ordinal carriers. Its value on arbitrary
mixed inputs is determined locally on the free vectors. -/
noncomputable section
namespace IU.Model1636.Hosts.Binary
open Steps IU1632 IU1633 IU1645 TG
open scoped Classical
abbrev Two (A : Type) [CompleteBooleanAlgebra A] := TensorName A (Fin 2) lam
def duo {I : Type} (x y : I) (i : Fin 2) := if i = 0 then x else y
@[simp] theorem duo_fst {I : Type} (x y : I) : duo x y 0 = x := rfl
@[simp] theorem duo_snd {I : Type} (x y : I) : duo x y 1 = y := rfl
theorem eta {I : Type} (f : Fin 2 → I) : duo (f 0) (f 1) = f := by
  funext i; fin_cases i <;> rfl

theorem upd0 [DecidableEq (Fin 2)] {I : Type} (f : Fin 2 → I) (z : I) :
    Function.update f 0 z = duo z (f 1) := by
  funext i; fin_cases i <;> simp
theorem upd1 [DecidableEq (Fin 2)] {I : Type} (f : Fin 2 → I) (z : I) :
    Function.update f 1 z = duo (f 0) z := by
  funext i; fin_cases i <;> simp

variable {A : Type} [CompleteBooleanAlgebra A] {p q : A}
  (F : Operation A (Fin 2)) {r : V → RealName A} (hr : Bijection r)

def form (r : V → RealName A) : X →ₗ[K] X →ₗ[K] Y A :=
  Finsupp.linearCombination K fun i : J => Finsupp.linearCombination K fun j : J =>
    asY (F.run (duo (r i.2) (r j.2)))

theorem form_single (i j : J) : form F r (basis i) (basis j) =
    asY (F.run (duo (r i.2) (r j.2))) := by
  rw [form,basis,Finsupp.linearCombination_single,one_smul,basis,
    Finsupp.linearCombination_single,one_smul]

def app (x y : Point A) : Point A :=
  x.mix fun i => y.mix fun j => writeY hr (form F r (code.symm i) (code.symm j))
def host : Two A where
  input _ := group code
  output := out hr
  op x := app F hr (x 0) (x 1)

theorem app_at {x y : Point A} {u v : X} (hx : At code q x u) (hy : At code q y v) :
    q ≤ (app F hr x y).agree (writeY hr (form F r u v)) := by
  have h := Test.trans
    (hx.piece.trans (x.mix_at (fun i => y.mix fun j =>
      writeY hr (form F r (code.symm i) (code.symm j))) (code u)))
    (hy.piece.trans (y.mix_at (fun j =>
      writeY hr (form F r (code.symm (code u)) (code.symm j))) (code v)))
  rw [code.symm_apply_apply,code.symm_apply_apply] at h
  exact h

theorem app_congr {x y z t : Point A} (hx : q ≤ x.agree z) (hy : q ≤ y.agree t) :
    q ≤ (app F hr x y).agree (app F hr z t) := by
  refine casesName code q x fun b hb u hu => casesName code b y fun c hc v hv => ?_
  exact Test.trans (app_at F hr (hu.mono hc) hv) (rev (app_at F hr
    ((hu.mono hc).move (rev ((hc.trans hb).trans hx))) (hv.move (rev ((hc.trans hb).trans hy)))))

theorem app_linear {x y z : Point A} {u v w : X} (hx : At code q x u)
    (hy : At code q y v) (hz : At code q z w) :
    q ≤ (app F hr ((group code).mul x z) y).agree
      ((out hr).mul (app F hr x y) (app F hr z y)) ∧
    q ≤ (app F hr x ((group code).mul y z)).agree
      ((out hr).mul (app F hr x y) (app F hr x z)) := by
  have e := app_at F hr hx hy
  have m {a b c d : Point A} (ha : q ≤ a.agree c) (hb : q ≤ b.agree d) :
      q ≤ ((out hr).mul a b).agree ((out hr).mul c d) :=
    (output hr).ab.1.mul_congr _ le_top _ _ _ _ le_top le_top ha hb
  constructor
  · refine Test.trans (app_at F hr (hx.add hz) hy)
      (Test.trans ?_ (rev (m e (app_at F hr hz hy))))
    rw [matchY hr,out_mul,read_write,read_write,read_write,map_add,LinearMap.add_apply]
  · refine Test.trans (app_at F hr hx (hy.add hz))
      (Test.trans ?_ (rev (m e (app_at F hr hx hz))))
    rw [matchY hr,out_mul,read_write,read_write,read_write,map_add]

theorem host_laws : (host F hr).Laws ⊤ := by
  refine ⟨fun _ => abelian code _,(output hr).ab,fun _ _ _ _ => le_top,
    fun _ _ _ _ _ _ he => app_congr F hr (he 0) (he 1),?_⟩
  intro q _ x _ i y _
  refine casesTuple code q x fun b _ u hu => casesName code b y fun c hc v hv => ?_
  have m := app_linear F hr ((hu 0).mono hc) ((hu 1).mono hc) hv
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with rfl|rfl
  · simpa only [host,Function.update_self,Function.update_of_ne one_ne_zero] using m.1
  · simpa only [host,Function.update_self,Function.update_of_ne zero_ne_one] using m.2

theorem app_label {i j : V} (l k : V → Point A) :
    readY r (app F hr (tag l i).val (tag k j).val) =
      asY (F.run (duo (realOfColor r (l i)) (realOfColor r (k j)))) := by
  let z := asY (F.run (duo (realOfColor r (l i)) (realOfColor r (k j))))
  suffices e : (⊤ : A) ≤ (app F hr (tag l i).val (tag k j).val).agree (writeY hr z) by
    rw [(IU1631.agree_eq_top_iff _ _).mp (top_unique e),read_write]
  refine casesName (Equiv.refl V) ⊤ (l i) fun b _ u hu =>
    casesName (Equiv.refl V) b (k j) fun c hc v hv => ?_
  refine Test.trans (app_at F hr (tag_at l (hc.trans hu.piece)) (tag_at k hv.piece)) ?_
  rw [matchY hr,read_write,read_write,form_single,masked]
  exact F.congr c _ _ (by
    intro a n
    fin_cases a
    · exact (realOfColor_at r _ u (hc.trans hu.piece) n).symm
    · exact (realOfColor_at r _ v hv.piece n).symm)

end IU.Model1636.Hosts.Binary

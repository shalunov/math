import IntegralFit1636

/-! The literal binary TensorName and its evaluation on sections of
any globally typed guest. The three sorts have independent carriers. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1631 IU1632 IU1645 Sec
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A]
    (C : Code (inner A)) (O : Code (outer A)) (H : SquareHost A)

abbrev Tensor (A : Type) [CompleteBooleanAlgebra A] := TensorName A (Fin 2) lam

def host : Tensor A where
  input _ := C.group
  output := O.group
  op x := O.enc ((matrix C H).product (C.dec (x 0)) (C.dec (x 1)))

theorem update0 {J : Type} [DecidableEq (Fin 2)] (x : Fin 2 → J) (v : J) :
    Function.update x 0 v = pair v (x 1) := by
  funext i
  fin_cases i <;> simp [pair]

theorem update1 {J : Type} [DecidableEq (Fin 2)] (x : Fin 2 → J) (v : J) :
    Function.update x 1 v = pair (x 0) v := by
  funext i
  fin_cases i <;> simp [pair]

theorem laws : (host C O H).Laws ⊤ := by
  have l := (matrix C H).product_bi
  refine ⟨fun _ => C.abelian,O.abelian,fun _ _ _ _ => O.mem _,?_,?_⟩
  · intro q _ x y _ _ e
    exact O.exact_code.mpr (l.congr (C.dec_congr (e 0)) (C.dec_congr (e 1)))
  intro q _ x _ i y _
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [@update0 _ (fun a b => Classical.propDecidable (a = b)),@update0 _ (fun a b => Classical.propDecidable (a = b))]
    apply O.exact_code.mpr
    exact (outer A).trans ((l.left _).congr (C.read _))
      ((outer A).trans ((l.left _).add _ _) ((outer A).symm ((outer A).add (O.read _) (O.read _))))
  · rw [@update1 _ (fun a b => Classical.propDecidable (a = b)),@update1 _ (fun a b => Classical.propDecidable (a = b))]
    apply O.exact_code.mpr
    exact (outer A).trans ((l.right _).congr (C.read _))
      ((outer A).trans ((l.right _).add _ _) ((outer A).symm ((outer A).add (O.read _) (O.read _))))

namespace Guest
variable {T : Tensor A} (h : T.Laws ⊤)
abbrev Left (h : T.Laws ⊤) := Sec (h.inputs 0)
abbrev Right (h : T.Laws ⊤) := Sec (h.inputs 1)

theorem typed (x : Left h) (y : Right h) : T.typed ⊤ (pair x.val y.val) := by
  intro i;fin_cases i
  · exact x.mem
  · exact y.mem

def op (x : Left h) (y : Right h) : Sec h.out :=
  ⟨T.op (pair x.val y.val),h.mem _ le_rfl _ (typed h x y)⟩

theorem congr {p : A} {x z : Left h} {y t : Right h}
    (hx : p ≤ x.val.agree z.val) (hy : p ≤ y.val.agree t.val) :
    p ≤ (op h x y).val.agree (op h z t).val := by
  refine h.congr p le_top _ _ (fun i => le_top.trans (typed h x y i))
    (fun i => le_top.trans (typed h z t i)) ?_
  intro i;fin_cases i
  · exact hx
  · exact hy

theorem bi : Bi (secSpace (h.inputs 0)) (secSpace (h.inputs 1)) (secSpace h.out) (op h) := by
  refine ⟨fun y => ⟨fun e => congr h e (le_top.trans (Index.agree_self _).ge),?_⟩,
    fun x => ⟨fun e => congr h (le_top.trans (Index.agree_self _).ge) e,?_⟩⟩
  · intro p x z
    have a := h.additive ⊤ le_rfl _ (typed h x y) 0 z.val z.mem
    rw [@update0 _ (fun a b => Classical.propDecidable (a = b)),@update0 _ (fun a b => Classical.propDecidable (a = b))] at a
    exact le_top.trans a
  · intro p y z
    have a := h.additive ⊤ le_rfl _ (typed h x y) 1 z.val z.mem
    rw [@update1 _ (fun a b => Classical.propDecidable (a = b)),@update1 _ (fun a b => Classical.propDecidable (a = b))] at a
    exact le_top.trans a

theorem into (m : Map (secSpace h.out) (inner A)) :
    Bi (secSpace (h.inputs 0)) (secSpace (h.inputs 1)) (inner A)
      (fun x y => m.run (op h x y)) :=
  ⟨fun y => ((bi h).left y).comp m.linear,fun x => ((bi h).right x).comp m.linear⟩
end Guest
end IU.Model1636.Integral

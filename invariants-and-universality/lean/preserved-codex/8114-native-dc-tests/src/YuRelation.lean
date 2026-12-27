import YuTail

/-! The joint relative randomness relation, with both variables ranging
over the reals of M. The membership definition quantifies over actual
function graphs and open codes of M. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {v : Γ → Fn M}

theorem enumeratesD (a : FnV A v) (b : RV A x) :
    D A (fun z => Enumerates (v z) (x z)) := by
  apply D.allN; apply D.allN
  let j := (Num.norm (V.last A)).up
  let w := Num.norm (V.last A.up)
  apply D.iff (markD b.up.up j w)
  apply D.exN
  exact (a.up.up.up.call (j.up.cp (Num.norm (V.last _)))).eq ((Num.const 1).cp w.up)

theorem budgetD (b : RV A x) : D A (fun z => Budget (x z)) := by
  apply D.allN; apply D.allN
  let j := (Num.norm (V.last A)).up
  let n := Num.norm (V.last A.up)
  exact (stretchD (chargeD b.up.up j n) j.s).le (stretchD (Num.const _) n)

theorem mlD (a : RV A x) (b : RV A y) : D A (fun z => MartinLof (x z) (y z)) := by
  let P := fun z (s : M.obj) => ∀ W : Real M,
    Computes (bit (x z)) (val M s) → Enumerates (val M s) W → Budget W →
    ∃ j, ¬OpenAt W j (y z)
  apply D.congr (p:=fun z => ∀ s, P z s)
  · apply D.all
    apply D.allR
    let f := (FnV.rd (V.last A)).up
    let w := RV.view (V.last A.up)
    apply D.imp (D.comp a.up.up.bit f)
    apply D.imp (enumeratesD f w)
    apply D.imp (budgetD w)
    apply D.exN
    exact (openD w.up (Num.norm (V.last _)) b.up.up.up).neg
  intro z
  constructor
  · intro h g W c u t
    obtain ⟨s,d⟩ := c.1
    have q := h s W
    rw [d.fun_eq] at q
    exact q c u t
  exact fun h s W => h _ W

theorem random_pairs (M : Model.{u}) :
    ∃ P : M.obj,
      (∀ z, M.mem z P ↔ ∃ a b : Real M, z = M.ordered a.v b.v ∧ MartinLof a b) ∧
      (∀ a b : Real M, M.mem (M.ordered a.v b.v) P ↔ MartinLof a b) ∧
      ∀ a : Real M, ∃ F : M.obj, M.sub F (M.power M.omega) ∧
        (∀ b : Real M, M.mem b.v F ↔ ¬M.mem (M.ordered a.v b.v) P) ∧ FairNull M F := by
  let R := M.power M.omega
  let Q := fun z => ∃ a b : Real M, z = M.ordered a.v b.v ∧ MartinLof a b
  have d : D (base M) Q := by
    apply D.exR; apply D.exR
    let a := (RV.view (V.last (base M))).up
    let b := RV.view (V.last (base M).up)
    exact ((V.root M).up.up.eq (a.v.ord b.v)).and (mlD a b)
  obtain ⟨P,p⟩ := sep (M.power (M.power R)) d
  have t (z) : M.mem z P ↔ Q z := by
    rw [p]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨a,b,rfl,_⟩ := h
    exact pair_bound ((M.power_spec _ _).mpr a.sub) ((M.power_spec _ _).mpr b.sub)
  have s (a b : Real M) : M.mem (M.ordered a.v b.v) P ↔ MartinLof a b := by
    rw [t]
    refine ⟨?_,fun h => ⟨_,_,rfl,h⟩⟩
    rintro ⟨u,v,e,h⟩
    obtain ⟨w,l⟩ := op_inj (M:=M) e
    rwa [Real.ext w,Real.ext l]
  refine ⟨P,t,s,fun a => ?_⟩
  obtain ⟨F,h,e,n⟩ := internal_conull a
  exact ⟨F,h,fun b => (e b).trans (not_congr (s a b).symm),n⟩

end IU8114

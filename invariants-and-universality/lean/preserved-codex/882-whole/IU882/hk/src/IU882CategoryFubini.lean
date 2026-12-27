import IU882CategorySections
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Baire
open Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {p q f : Fn M} {x y z : Real M} {r t : Γ → Real M}


theorem dEven (u : RV A r) : RV A (fun i => evenPart (r i)) := by
  have j := Num.norm (V.last A)
  exact FnV.tape (t:=fun i k => bit (r i) (ev k)) (u.up.bit.call (j.add j))
theorem dOdd (u : RV A r) : RV A (fun i => oddPart (r i)) := by
  have j := Num.norm (V.last A)
  exact FnV.tape (t:=fun i k => bit (r i) (S (ev k))) (u.up.bit.call (j.add j).s)

theorem disjoint {E : Real M → Real M → Prop}
    (h : Comeager M (fun r => Comeager M (E r)))
    (k : Comeager M (fun r => Comeager M fun s => ¬ E r s)) : False := by
  obtain ⟨_,a,b⟩ := baire (large_and h k)
  obtain ⟨_,c,d⟩ := baire (large_and a b)
  exact d c

theorem interchange (ad : AD M) (H : M.obj) :
    Comeager M (fun x => Comeager M fun y => M.atPair H (cls x) (cls y)) ↔
    Comeager M (fun y => Comeager M fun x => M.atPair H (cls x) (cls y)) := by
  let E := fun x y : Real M => M.atPair H (cls x) (cls y)
  let P := fun z => E (evenPart z) (oddPart z)
  have d : Testable P := fun r => ((vCls (dEven r)).ord (vCls (dOdd r))).mem (V.const _)
  have e (x y : Real M) (h : E0 x y) : P x ↔ P y := by
    have j := (interleave_iff (evenPart x) (oddPart x) (evenPart y) (oddPart y)).mp
      (by rwa [interleave_split,interleave_split])
    unfold P E
    rw [(cls_eq _ _).mpr j.1,(cls_eq _ _).mpr j.2]
  rcases dichotomy (P:=P) ad d e with a|a
  · have k := bothOrders (E:=E) a
    exact iff_of_true k.1 k.2
  · have k := bothOrders (E:=fun x y => ¬ E x y) a
    exact iff_of_false (fun t => disjoint (E:=E) t k.1)
      (fun t => disjoint (E:=fun y x => E x y) t k.2)

variable {K : M.obj}
theorem catBig (k : CategoryQ M K) {p : M.obj → Prop} (d : D (base M) p) :
    Big M K p ↔ Comeager M (fun x => p (cls x)) := by
  obtain ⟨A,t⟩ := sep (Q M) d
  have j : M.sub A (Q M) := fun _ l => ((t _).mp l).1
  have e (x : Real M) : M.mem (cls x) A ↔ p (cls x) :=
    (t _).trans (and_iff_right ((q_spec _).mpr ⟨_,rfl⟩))
  rw [big_congr (q:=fun x => M.mem x A) k.1 (fun x l => by rw [t,and_iff_right l]),
    k.1.big_iff j,k.2 A j]
  exact ⟨fun a => large_mono a fun x => (e x).mp,fun a => large_mono a fun x => (e x).mpr⟩

theorem catTwice (k : CategoryQ M K) (P : M.obj → M.obj → Prop)
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → M.obj}, V A x → V A y →
      D A (fun i => P (x i) (y i))) :
    (Big M K fun x => Big M K fun y => P x y) ↔
      Comeager M (fun x => Comeager M fun y => P (cls x) (cls y)) := by
  rw [catBig k (dBig K (d (V.root M).up (V.last _)))]
  have e (x : Real M) := catBig k (d (V.const (cls x)) (V.root M))
  exact ⟨fun a => large_mono a fun x => (e x).mp,fun a => large_mono a fun x => (e x).mpr⟩

theorem category_fubini (ad : AD M) : CategoryFubini M := by
  obtain ⟨K,k⟩ := categoryLaw ad
  refine ⟨K,k,fun H => ?_⟩
  exact (catTwice k (M.atPair H) (fun a b => (a.ord b).mem (V.const H))).trans
    ((interchange ad H).trans
      (catTwice k (fun y x => M.atPair H x y) (fun b a => (a.ord b).mem (V.const H))).symm)
end IU882.Baire

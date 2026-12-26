import IU632BlocksStep

/-! Select least extension codes and iterate within the model. -/
namespace InvariantsUniversality.Chapter6.InternalJ.Blocks
open IU823FO IU823FO.TraceP
noncomputable section
universe u
variable {M : Model.{u}} {H : Real M → Real M}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

def advance (H : Real M → Real M) (_ a : N M) := pick 0 (Least (Extends H a))
def run (H : Real M → Real M) : Fn M := iter (start M) (advance H)

section
variable {Γ : Type u} {A : Ctx M Γ} {a b : Γ → N M} {x : Γ → Real M}

private theorem allR {p : Γ → Real M → Prop}
    (h : D A.up (fun t => p t.1 (view M t.2))) : D A (fun t => ∀ x, p t x) :=
  (D.exR (r := fun t x => ¬ p t x) h.neg).neg.congr fun _ => by simp

private theorem numBit (hx : RV A x) (ha : Num A a) :
    Num A (fun t => bit (x t) (a t)) := hx.bit.call ha

private theorem d_good (h : Acts H) (ha : Num A a) : D A (fun t => Good H (a t)) := by
  unfold Good UniformTail left mid word bound
  repeat' first | with_reducible apply allR | with_reducible apply numBit
                | with_reducible apply Acts.rv h | fo7

private theorem d_fits (ha : Num A a) (hb : Num A b) (hx : RV A x) :
    D A (fun t => Fits (a t) (b t) (x t)) := by
  unfold Fits Common left mid word
  repeat' first | with_reducible apply numBit | fo7
  all_goals exact hx.up

private theorem d_extends (h : Acts H) (ha : Num A a) (hb : Num A b) :
    D A (fun t => Extends H (a t) (b t)) := by
  unfold Extends Locked left mid cutAt bound
  repeat' first | with_reducible apply d_good h | with_reducible apply allR
                | with_reducible apply d_fits | with_reducible apply numBit
                | with_reducible apply Acts.rv h | fo7

end

theorem step_def (h : Acts H) : Step (advance H) := by
  intro Γ A i a _ ha
  unfold advance
  apply Num.pick
  unfold Least
  repeat' first | with_reducible apply d_extends h | fo2

theorem run_inside (h : Acts H) : Inside (run H) := by
  apply graph_exists
  exact Num.iter (s := fun _ => advance H) (Num.const _) (Num.norm (V.root M))
    (step_def h (Num.norm (V.last _).up) (Num.norm (V.last _)))

theorem run_zero (h : Acts H) : run H 0 = start M := iter_zero _ (step_def h)

theorem run_steps (h : Acts H) (hc : Cont H) (he : Reduces H) (hu : TailRefine H) :
    ∀ i, Good H (run H i) ∧ Extends H (run H i) (run H (S i)) := by
  have adv (i) (ha : Good H (run H i)) : Extends H (run H i) (run H (S i)) := by
    obtain ⟨b, hb⟩ := least_exists (p := Extends H (run H i))
      (d_extends h (Num.const _) (Num.norm (V.root M))) (extend hc he hu ha)
    have eq : run H (S i) = b := (iter_succ _ (step_def h) i).trans
      (pick_spec (p := Least (Extends H (run H i))) hb
        (fun _ k => anti (k.le hb.1) (hb.le k.1)))
    rw [eq]
    exact hb.1
  intro i
  have ok : Good H (run H i) := by
    apply D.ind (r := fun n => Good H (run H n)) _ _ _ i
    · exact d_good h ((FnV.fixed (run_inside h)).call (Num.norm (V.root M)))
    · rw [run_zero h]
      exact initial H
    · exact fun j hj => (adv j hj).1
  exact ⟨ok, adv i ok⟩

end
end InvariantsUniversality.Chapter6.InternalJ.Blocks

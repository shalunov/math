import ChartRoster874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

variable {E D P K O a μ : B.obj}
open IU862.Native.Bridge IU822Internal.DiagProb
open IU.SmallTests.DMeasure
variable {s v r : B.obj}


open IU892Transfer (native)
local notation "RZ" => native (sm_zf z) (sm_omega z)
open IU862.Native.Iteration.Raw
open IU821FO (Cyl stretch pow)
open IU892Transfer (bits)
variable {b t : B.obj}


variable {j l : N B}


include z
theorem fold_step {P : N RZ → Prop} (hc : maps B.toSets B.omega B.two C) (f : NativeFair B μ)
    {u : Fn RZ} (h : IU821FO.Lists P (ordN z m) u)
    (p : ∀ v, P v → IU821FO.Level (ordN z j) v) (a : i < m)
    (q : runRegion (C:=C) z (ordN z j) u (ordN z i) x)
    (r : runRegion (C:=C) z (ordN z j) u (ordN z (S i)) y)
    (w : read B μ (pull B x) = wt j i) : read B μ (pull B y) = wt j (S i) := by
  rw [ord_succ] at r
  have l : ordN z i < ordN z m := a
  obtain ⟨A,g,e⟩ := singleton_weight z hc f j (p _ (h.has l))
  have bx := ((translated_spec _).mp
    (region_mem z hc (firstSet u (ordN z i)) (ordN z j) q)).2
  have bA := ((translated_spec _).mp
    (region_mem z hc (fun t => t = u (ordN z i)) (ordN z j) g)).2
  have b (t : B.obj) : B.mem t y ↔ B.mem t x ∨ B.mem t A := by
    let v := Cyl (bits (sm_zf z) (sm_omega z) t) (ordN z j)
    exact (r t).trans ((and_congr Iff.rfl (initial_step h l v).1).trans
      (and_or_left.trans (or_congr (q t).symm (g t).symm)))
  have d (t) : ¬ (B.mem t (pull B x) ∧ B.mem t (pull B A)) := by
    rintro ⟨m,n⟩
    exact (initial_step h l _).2 ⟨((q _).mp ((pull_spec _ _).mp m).2).2,
      ((g _).mp ((pull_spec _ _).mp n).2).2⟩
  have e' : pull B y = TapeUnion B (pull B x) (pull B A) := by
    apply B.ext
    intro t
    rw [pull_spec,tapeUnion_spec,pull_spec,pull_spec,b,and_or_left]
  rw [e',probability_add_two f.1 bx bA d,w,e,wt_succ]

theorem fold_weight {P : N RZ → Prop} (hc : maps B.toSets B.omega B.two C) (f : NativeFair B μ)
    (h : IU821FO.Card P (ordN z m)) (p : ∀ v, P v → IU821FO.Level (ordN z j) v)
    (e : IU892Transfer.Region C (fun x => P (Cyl (bits (sm_zf z) (sm_omega z) x) (ordN z j))) x) :
    read B μ (pull B x) = wt j m := by
  obtain ⟨u,h⟩ := h
  obtain ⟨g,b⟩ := run_roster z C (ordN z j) (fnVal RZ u)
  have k : ∀ i : N B, i ≤ m → read B μ (pull B (read B g i.v)) = wt j i := by
    apply D.ind (r:=fun i => i ≤ m → read B μ (pull B (read B g i.v)) = wt j i)
    · have a := Num.norm (V.root B)
      exact (a.le (Num.const m)).imp (((V.const μ).rd (vPull ((V.const g).rd a.v))).eq (dwt j a))
    · intro _
      have r := b 0
      rw [ord_zero] at r
      have t : read B g (0 : N B).v = B.empty := by
        apply z.empty_ext
        intro y w
        obtain ⟨i,l,_⟩ := ((r y).mp w).2
        exact lt0 i l
      rw [t,lawLift_pull_empty,f.1.2.1,wt_zero]
    · intro i t l
      exact fold_step z hc f h p (Sle.mp l) (b _) (b _) (t (le_of_lt (Sle.mp l)))
  have eq : x = read B g m.v := B.ext _ _ fun y =>
    (e y).trans ((and_congr Iff.rfl (h.2 _)).trans ((b m) y).symm)
  rw [eq]
  exact k _ (refl _)

#print axioms fold_step
#print axioms fold_weight
end IU874.Link

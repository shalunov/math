import MartinLR.Recovery.AllLevels
open IU16410 IU823FO IU821FO IU8111 IU8114
open Classical RR.Internal RR.Internal.Rounding FirstJump.Coding.Internal
noncomputable section
namespace MartinLR.Recovery.Signed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {s f : Fn M} {x y r t R : Real M} {n m d i j l k : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}
variable {a b c e p q u z w B : N M} {g h : Fn M}
variable {P Q : N M → Prop} {G : Γ → Fn M}
variable {H : N M → Real M → N M → Fn M}
variable {Z : N M → Real M} {Z' : Γ → N M → Real M}

def totalCost (H : N M → Real M → N M → Fn M) (d m q : N M) :=
  let w := historyAt H d
  accum (levels H d w m q) (pow (spanBits d w))

/-- Equation (3) on the internal L1 grids, for every internal partial
sum of levels and all sufficiently fine approximations q. -/
theorem depth_budget (a : Majorant H) (d m : N M) :
    Later fun q => stretch (totalCost H d m q) (target d) ≤
      stretch (mass q) (width (strong H) d) := by
  let w := historyAt H d
  have u : Later (fun q => ∀ i, i < pow (spanBits d w) →
      stretch (levels H d w m q i) (stateBits d w) ≤ stretch (mass q) (samples d w)) := by
    apply finite_later (P:=fun i q => stretch (levels H d w m q i) (stateBits d w)
      ≤ stretch (mass q) (samples d w))
    · exact fun i q => (stretchD (levelsD a.internal (Num.const _) (Num.const _)
        (Num.const _) q i) (Num.const _)).le (stretchD (massD q) (Num.const _))
    exact fun _ t => all_levels a _ t
  apply u.map
  intro q hq
  have g := sum_box (scale_in (levels_in a.internal d w m q) (stateBits d w)) hq
  rw [sum_scale (levels_in a.internal _ _ _ _),stateBits,stretch_assoc] at g
  rw [strong_width]
  exact cancel_stretch g

/-- The common finite list represents the actual pre-draw state.
The index is chosen before the fresh block, uniformly in n and q. -/
theorem represents (a : GridDef H) (d : N M) (x r t : Real M) :
    ∃ i, i < pow (spanBits d (historyAt H d)) ∧
      ∀ q n, delta H d (historyAt H d) i q n = normOne q
        (rows H (nextTape (strong H) d x r t) n q (pow (width (strong H) d)))
        (rows H (fun _ => vd (strong H) d x (join r t)) n q (pow (width (strong H) d))) := by
  let s := strong H
  let w := historyAt H d
  let y := join r t
  have l : Level (ev (pos s d)) (stateWord s d x y) := ⟨_,rfl⟩
  have e : spanBits d w = ev (pos s d) := by
    unfold s strong
    rw [pos_eq]
    rfl
  let i := FirstJump.Coding.Internal.slot (ev (pos s d)) (stateWord s d x y)
  have b : atom d w i = stateWord s d x y := by rw [atom,e];exact (FirstJump.Coding.Internal.slot_spec l).2
  have u := strong_clock a
  have c := (state_rep u d x y).2
  have z : parentAt d w i = vd s d x y := by
    rw [parentAt,b,stateParent]
    unfold w historyAt
    rw [stage_history (clockStep (issueD a))]
    exact c.1
  have v : bitAt d w i = bit (stream x y) d := by rw [FirstJump.Coding.Internal.bitAt,b];exact c.2
  refine ⟨i,show i < pow (spanBits d w) by rw [e];exact (FirstJump.Coding.Internal.slot_spec l).1,fun q n => ?_⟩
  change variation H (parentAt d w i) d (bitAt d w i) n (samples d w) (atDepth H d) q = _
  rw [z,v,←show width s d = samples d w from strong_width H d,variation]
  have g : rows H (nextTape s d x r t) n q (pow (width s d)) =
      rows H (children (vd s d x y) d (bit (stream x y) d)
        (atDepth H d)) n q (pow (width s d)) := by
    funext j
    apply sum_eq (byIndex a (nextSeq u.inside d x r t) n q j)
      (byIndex a (kids _ _ _ _) n q j)
    intro k hk
    exact congrArg (fun z => H n z q j) (sampled_vertex u x r t d _ (strong_table H d) hk)
  exact congrArg (fun r' => normOne q r' (rows H (fun _ => vd s d x y) n q
    (pow (width s d)))) g.symm
end MartinLR.Recovery.Signed

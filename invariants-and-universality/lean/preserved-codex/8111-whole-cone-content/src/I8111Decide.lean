import I8111Cover

/-! Set-alphabet open determination with two actual strategies in the corresponding branches, and descent from an open preimage. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T D : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


open Reachability

def Determined (T : Tree M) (P : M.obj) := HasWin T P True ∨ HasWin T P False

theorem avoiding (ac : Brief824.Relative.choice M.toSets) (d : Defense T H True X Q) :
    ∃ s, Strategy T False s ∧ ∀ p, Path T p → Follows M False s p → ¬Hits M H p := by
  obtain ⟨_,o,L,m,i,_⟩ := ac T.alphabet
  let R := d.pruned.tree
  let μ := fun h => if M.mem h Q then select R L h else select T L h
  have e := draw_spec (turns T False M.omega) (F:=μ)
    (V.ite ((V.root M).mem (V.const Q)) (selectD R L (V.root M)) (selectD T L (V.root M)))
  have legal (h) (a : M.mem h (turns T False M.omega)) : OptionAt T h (μ h) := by
    unfold μ
    split
    next t =>
      have u := (select_spec (T:=R) o m i t).1
      exact ⟨u.1,d.pruned.sub _ u.2⟩
    exact (select_spec (T:=T) o m i ((turns_iff _ _ _ _).mp a).1).1
  refine ⟨_,⟨e.maps (fun h u => (legal h u).1),fun h u => ?_⟩,fun p b f => d.avoids p ⟨b,?_⟩⟩
  · rw [e.get u]
    exact (legal h u).2
  intro n
  apply D.ind (r:=fun j => M.mem (cut p j) Q)
    ((cutD (V.const p) (Num.norm (V.root M))).mem (V.const Q)) _ _ n
  · rw [cut_zero]; exact d.pruned.root
  intro j h
  rw [← path_child b j]
  by_cases t : Turn True j
  · exact d.all_moves _ h (by rwa [b.depth_eq]) _ (path_option b _)
  have y := (TreeGame.other_turn j).mpr t
  rw [f j j.ok y,e.get (b.own y j.ok)]
  unfold μ
  rw [ite_eq_left h]
  exact (select_spec (T:=R) o m i h).1.2

theorem open_determined (ac : Brief824.Relative.choice M.toSets)
    (a : (chart T).IsOpen ((chart T).test P)) : Determined T P := by
  let H := missing T (complement T P)
  have sub : M.sub H T.nodes := fun _ h => ((missing_iff _ _ _).mp h).1
  have u : ClosedPayoff T (complement T P) := by
    refine ⟨fun _ h => (paths_iff _ _).mpr ((complement_iff _ _ _).mp h).1,?_⟩
    have e : (fun x => ¬ (chart T).test (complement T P) x) = (chart T).test P := by
      funext x
      apply propext
      change (¬M.mem x.val (complement T P)) ↔ M.mem x.val P
      rw [complement_iff,and_iff_right x.2,not_not]
    rwa [e]
  have code (p) (w : Path T p) : M.mem p P ↔ Hits M H p := by
    have e := complement_code u w
    rwa [complement_iff,and_iff_right w,not_not] at e
  obtain ⟨_,_,_,_,_,⟨_,s,v,_,x⟩|⟨_,_,d,_⟩⟩ := set_open_reachability T H sub True ac
  · exact .inl ⟨s,v,fun p w y => iff_true_intro ((code _ w).mpr (x p w y))⟩
  obtain ⟨s,v,x⟩ := avoiding ac d
  exact .inr ⟨s,v,fun p w y => iff_false_intro (fun z => x p w y ((code _ w).mp z))⟩

theorem covered_open (ac : Brief824.Relative.choice M.toSets)
    (d : Cover D T) (a : (chart D).IsOpen ((chart D).test (preimage d P))) : Determined T P :=
  (open_determined ac a).imp (descend_preimage d) (descend_preimage d)

theorem closed_determined (ac : Brief824.Relative.choice M.toSets)
    (c : ClosedPayoff T P) : Determined T P := by
  obtain ⟨d,v⟩ := closed_payoff_cover ac c 0
  exact covered_open ac d v.clopen.1

end IU8111DC.TreeGame.Challenge

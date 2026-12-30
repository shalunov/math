import IU13BMountPatternTerms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Frame.Uniform IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Pattern
set_option maxHeartbeats 37000000
set_option maxRecDepth 16000
variable {V : ZFCModel.{0}} {P Raw k X F N Var Global : V.obj}
variable {T T' : V.obj → V.obj → V.obj → Prop} {D D' : V.obj → Prop}

variable {q d e i j m a g U f x z y h r w Ω S : V.obj}
variable (s : Stock V P Raw k X F N Var Global)
variable (tr : ∀ U S, V.atPair X U S → V.isTrans U)
variable (large : ∀ U S, V.atPair X U S → V.sub V.omega U)

include s tr in
theorem local_formula {Q : Rule5.Local} (c : Rule5.Scope.codesIn Q) (dw : V.mem d V.omega)
    (l : Nat → Term V) (ok : ∀ j, (l j).good Var N Global d)
    (mem : ∀ U S, V.atPair X U S → ∀ r, V.mem r N → ∀ g, V.Map g V.omega U →
      ∀ j, V.mem ((l j).val r g) U) :
    Single V Raw k X F N (fun r U g => Q V U (fun j => (l j).val r g)) (fun j => V.mem j d) := by
  obtain ⟨φ,read⟩ := c
  exact (interpret s φ dw l ok).change (fun _ _ e _ n _ b =>
    read V _ (tr _ _ e) _ (mem _ _ e _ n _ b)) (fun _ _ h => h)

include s tr in
theorem at_indices {Q : Rule5.Local} (c : Rule5.Scope.codesIn Q) (dw : V.mem d V.omega)
    (l : Nat → V.obj) (ok : ∀ j, V.mem (l j) d) :
    Single V Raw k X F N (fun _ U g => Q V U (fun j => V.app g (l j))) (fun j => V.mem j d) :=
  local_formula s tr c dw (fun j => .index (l j)) ok
    (fun _ _ _ _ _ _ gm j => (gm.2 _ (V.omega_ord.1 _ dw _ (ok j))).1)

theorem empty_syntax (i : Nat) : Rule5.Scope.codesIn (fun M _ r => r i = M.empty) := by
  refine Rule5.Scope.changeCode (Rule5.Scope.ciBall i (Rule5.Scope.ciNot (Rule5.Scope.ciEq 0 0))) ?_
  intro M H r
  change (∀ x, M.mem x (r i) → ¬ x = x) ↔ _
  exact ⟨fun no => M.laws.ext _ _ fun x => ⟨fun h => (no _ h rfl).elim,
    fun h => (M.laws.empty_spec x h).elim⟩,fun eq x h => (M.laws.empty_spec _ (eq ▸ h)).elim⟩

def Number (V : ZFCModel.{0}) (Raw k X F N i : V.obj) :=
  Single V Raw k X F N (fun _ _ g => V.app g V.empty = i) (fun j => V.mem j V.one)

include s tr in
theorem bottom_index : Number V Raw k X F N V.empty :=
  at_indices s tr (empty_syntax 0) (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
    (fun _ => V.empty) (fun _ => at_top _ _)

include s tr large in
theorem next_index (iw : V.mem i V.omega) (prev : Number V Raw k X F N i) :
    Number V Raw k X F N (V.succ i) := by
  have ow := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  have nxt : Single V Raw k X F N
      (fun _ _ g => V.app g V.one = V.succ (V.app g V.empty)) (fun j => V.mem j V.two) :=
    at_indices s tr (next_code 0 1) (V.laws.infinity.1.2 _ ow)
      (fun j => if j = 0 then V.empty else V.one) (by
        intro j
        split
        · exact zero_successor ow
        exact at_top _ _)
  have both := conjoin s prev nxt
  have witness := exists_one s both (A := fun j => V.mem j V.one)
    (fun _ _ g x => x = i ∧ V.app g V.empty = V.succ i)
    (by
      intro U S us m mn g gm x xu f fm sh
      change V.app f V.empty = i ∧ V.app f (V.succ V.empty) = V.succ (V.app f V.empty) ↔ _
      rw [map_at fm sh.1,map_at fm (sh.2 _ V.laws.infinity.1.1)]
      exact and_congr_right fun eq => by rw [eq])
    (fun _ _ h => pred_lt ow (h.elim (fun p => below_top p) id))
  exact witness.change (fun _ _ us _ _ _ _ =>
    ⟨fun ⟨_,_,_,h⟩ => h, fun h => ⟨i,large _ _ us _ iw,rfl,h⟩⟩) (fun _ _ h => h)

end Arena.Policies.NodeCode.Pattern
end IU13B1.Neeman

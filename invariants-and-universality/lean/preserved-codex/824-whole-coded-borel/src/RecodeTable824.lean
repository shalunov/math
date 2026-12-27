import RecodeCert824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree.ConeMachine
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {Γ : Type u} {A : Ctx M Γ} {a : Γ → Real M} {i : Γ → N M} {s : Γ → M.obj}
variable {H K W E T r f : M.obj} {side : Bool}

def decodesTable (side : Bool) (W f Y : M.obj) :=
  ∀ r, real M.toSets r → ∀ E, Game.turns M.toSets E →
    ∀ T, Game.describes h W (M.app f r) T →
      ∀ x : Real M, Game.obeys M.toSets E T (binary x) side →
      ∀ n, bit (streamReal M (M.app Y r))
        (node (tape (otherStream side x)) (limit side n)) = bit x (playerIndex side n)

theorem bitEq {x y : Real M} {n m : N M} (e : bit x n = 1 ↔ bit y m = 1) :
    bit x n = bit y m := by
  rcases bits x n with a|a
  · rcases bits y m with b|b
    · exact a.trans b.symm
    · exact False.elim (nz ((e.mpr b).symm.trans a))
  · exact a.trans (e.mp a).symm

include h in
theorem recode_strategy (w : Approx.works M.toSets W) (side : Bool)
    (mf : codedMap M.toSets f) :
    ∃ Y, codedMap M.toSets Y ∧ decodesTable h side W f Y := by
  obtain ⟨H,K,d⟩ := addresses_exist h w
  obtain ⟨Y,c,e⟩ := table_map h d side mf
  refine ⟨Y,c,?_⟩
  intro r rr E t T dt x o n
  exact bitEq ((e r rr _).trans ⟨recQuery_faithful h d dt t o,
    recQuery_hit h d dt (Word.image mf.1 rr) t o⟩)

def mergePlay (side : Bool) (x b : Real M) :=
  if side then IU823FO.join x b else IU823FO.join b x

theorem merge_own (side : Bool) (x b : Real M) (i : N M) :
    bit (mergePlay side x b) (playerIndex side i) = bit x i := by
  cases side
  · exact (join_spec b x i).2
  · exact (join_spec x b i).1

theorem merge_other (side : Bool) (x b : Real M) (i : N M) :
    bit (mergePlay side x b) (playerIndex (!side) i) = bit b i := by
  cases side
  · exact (join_spec b x i).1
  · exact (join_spec x b i).2

theorem merge_opponent (side : Bool) (x b : Real M) :
    tape (otherStream side (mergePlay side x b)) = b :=
  Real.by_bit fun i => (other_bit _ _ i).trans (merge_other _ _ _ _)

variable {Y : M.obj} {x b : Real M}

theorem decode_merge (d : decodesTable h side W f Y) (rr : real M.toSets r)
    (t : Game.turns M.toSets E) (dt : Game.describes h W (M.app f r) T)
    (o : Game.obeys M.toSets E T (binary (mergePlay side x b)) side) (n : N M) :
    bit (streamReal M (M.app Y r)) (node b (limit side n)) = bit x n := by
  have e := d _ rr _ t _ dt _ o n
  rwa [merge_opponent,merge_own] at e

theorem decode_reduces (d : decodesTable h side W f Y) (rr : real M.toSets r)
    (t : Game.turns M.toSets E) (dt : Game.describes h W (M.app f r) T)
    (o : Game.obeys M.toSets E T (binary (mergePlay side x b)) side) :
    tle M.toSets (binary x) (binary (IU823FO.join (streamReal M (M.app Y r)) b)) :=
  table_read h side b _ _ (decode_merge h d rr t dt o)

end Brief824.Degree.ConeMachine

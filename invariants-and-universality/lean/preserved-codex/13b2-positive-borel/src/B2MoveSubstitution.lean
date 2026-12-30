import B2MoveSlots
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

def sharpSame (V : ZFCModel.{0}) (B : V.obj) (s t : Nat → V.obj) :=
  ∀ f, sharpSat V B s f ↔ sharpSat V B t f

theorem sharpSame.rev (h : sharpSame V B s t) : sharpSame V B t s :=
  fun f => (h f).symm

theorem sharpSame.slots (h : sharpSame V B s t) (d : Nat → Formula) (n : Nat)
    (F : Formula) (w : Nat → V.obj)
    (hw : ∀ i, i < n → sharpLiteralConstructible V B (w i) ∧ sharpSat V B (push (w i) s) (d i))
    (sat : sharpSat V B (tabulateBefore n w s) F) :
    ∃ v : Nat → V.obj,
      (∀ i, i < n → sharpLiteralConstructible V B (v i) ∧ sharpSat V B (push (v i) t) (d i)) ∧
      sharpSat V B (tabulateBefore n v t) F := by
  induction n generalizing F with
  | zero =>
    have a : tabulateBefore 0 w s = s := by funext i; simp [tabulateBefore]
    have b : tabulateBefore 0 w t = t := by funext i; simp [tabulateBefore]
    rw [a] at sat
    exact ⟨w,fun i e => (Nat.not_lt_zero _ e).elim,b.symm ▸ (h F).mp sat⟩
  | succ n ih =>
    have q := hw n (by omega)
    have b := (slot_truth B n (d n) F w s).mpr ⟨w n,q.1,q.2,by rw [slot_move]; exact sat⟩
    obtain ⟨v,r,y⟩ := ih _ (fun _ i => hw _ (by omega)) b
    obtain ⟨a,c,z,u⟩ := (slot_truth B n (d n) F v t).mp y
    let v' := fun i => if i = n then a else v i
    have e : v' n = a := by simp [v']
    have e' (i : Nat) (p : i < n) : v' i = v i := by simp [v',Nat.ne_of_lt p]
    have eq : tabulateBefore n v t = tabulateBefore n v' t := by
      funext i
      unfold tabulateBefore
      split
      · exact (e' i ‹_›).symm
      rfl
    refine ⟨v',?_,?_⟩
    · intro i p
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p) with rfl|j
      · rw [e]
        exact ⟨c,z⟩
      rw [e' _ j]
      exact r _ j
    rw [←slot_move,eq.symm,e]
    exact u

theorem sharpSame.transfer (h : sharpSame V B s t) (d : Nat → Formula) (F : Formula)
    (w : Nat → V.obj)
    (hw : ∀ i, sharpLiteralConstructible V B (w i) ∧ sharpSat V B (push (w i) s) (d i))
    (target : ∀ i, ∃ a, sharpLiteralConstructible V B a ∧ sharpSat V B (push a t) (d i))
    (sat : sharpSat V B w F) :
    ∃ v : Nat → V.obj,
      (∀ i, sharpLiteralConstructible V B (v i) ∧ sharpSat V B (push (v i) t) (d i)) ∧
      sharpSat V B v F := by
  let n := sharpFreeBound F
  have m : sharpSat V B (tabulateBefore n w s) F :=
    (sharp_finite_free_vars _ _ F _ _ (fun _ i => by simp [tabulateBefore,n,i])).mp sat
  obtain ⟨u,z,r⟩ := h.slots d n F w (fun i _ => hw i) m
  choose b e using target
  let v i := if i < n then u i else b i
  refine ⟨v,?_,(sharp_finite_free_vars _ _ F _ _ ?_).mp r⟩
  · intro i
    by_cases p : i < n
    · simpa only [v,ite_eq_left p] using z _ p
    simpa only [v,ite_eq_right p] using e i
  intro i j
  simp [v,n,j,tabulateBefore]

end IU13B2.Dyadic.InternalTree.Loom

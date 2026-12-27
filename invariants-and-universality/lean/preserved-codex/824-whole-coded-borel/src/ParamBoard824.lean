import OptSelect824
import I8111Read
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU824Pick
open Classical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {x y : Γ → Real M}

open IU8111DC IU8111DC.Packed

def combined (p : Plays M) := IU823FO.join (tape p.1.val) (tape p.2.val)

def parameterMap (a : Real M) : Chart.Continuous (plays M) (plays M) where
  map := fun p => (⟨bit a,bitIn a⟩,⟨bit (combined p),bitIn _⟩)
  raw := fun z => M.ordered (binary a)
    (binary (IU823FO.join (Brief824.Degree.PlayCode.first M z) (Brief824.Degree.PlayCode.second M z)))
  defn := fun v => (V.const _).ord
    (((FnV.rd (fstD v)).tape.join (FnV.rd (sndD v)).tape).bit.graph)
  correct := by
    intro p
    change Plays M at p
    change M.ordered _ (binary (IU823FO.join (Brief824.Degree.PlayCode.first M (addr p))
      (Brief824.Degree.PlayCode.second M (addr p)))) = _
    rw [Brief824.Degree.PlayCode.first_addr,Brief824.Degree.PlayCode.second_addr]
    rfl
  mod := by
    intro p n
    refine ⟨n,fun q u => ⟨fun _ _ => rfl,?_⟩⟩
    change Plays M at p q
    change Prefix (bit (combined p)) (bit (combined q)) n
    intro j t
    rcases parity j with ⟨i,rfl|rfl⟩
    · have l : i < n := llt (leP i i) t
      exact (join_spec _ _ i).1.trans ((p.1.2.bit_tape i).trans
        ((congrArg IU823FO.bool (u.1 i l)).trans ((q.1.2.bit_tape i).symm.trans (join_spec _ _ i).1.symm)))
    · have l : i < n := llt (leP i i) (trans (next _) t)
      exact (join_spec _ _ i).2.trans ((p.2.2.bit_tape i).trans
        ((congrArg IU823FO.bool (u.2 i l)).trans ((q.2.2.bit_tape i).symm.trans (join_spec _ _ i).2.symm)))

variable (h : Brief824.ZF M.toSets) {q r : M.obj}
def boardPayoff (M : Model.{u}) (q r : M.obj) (p : Plays M) :=
  Brief824.I M.toSets q (binary (combined p)) r

include h
theorem param_borel (c : Brief824.code M.toSets q) (e : Brief824.real M.toSets r) :
    (plays M).Borel (boardPayoff M q r) := by
  let a := Brief824.Degree.streamReal M r
  have m := (parameterMap a).preimage (Brief824.Degree.play_borel h c)
  have eq (x : Real M) : tape (bit x) = x :=
    Real.by_bit fun i => ((bitIn x).bit_tape i).trans (bit_bool _ _)
  change (plays M).Borel (fun p => Brief824.I M.toSets q
    (binary (tape (bit (combined p)))) (binary (tape (bit a)))) at m
  simp only [eq] at m
  have ar : binary a = r := Brief824.Degree.graph_streamReal (M:=M) h e
  rw [ar] at m
  exact m

theorem param_board (z : Brief824.Relative.choice M.toSets)
    (c : Brief824.code M.toSets q) (e : Brief824.real M.toSets r) :
    ∃ W : M.obj, ∃ v : Real M, IU8111DC.Reads v (WinSet M W) ∧
      (∀ p, WinSet M W p ↔ boardPayoff M q r p) ∧ (Wins M W True ∨ Wins M W False) := by
  have dc := dc_of_choice (M:=M) z
  obtain ⟨S,s,t⟩ := internal_sigma (playBasis M) dc
  obtain ⟨W,hW,y⟩ := param_borel h c e S s
  obtain ⟨v,d⟩ := ((t W).mp hW.2).2
  have f : WinSet M W = (plays M).test W :=
    funext fun p => propext (Reach.addr_wins W p)
  have bv : IU8111DC.Reads v (WinSet M W) := by rw [f]; exact d
  exact ⟨W,v,bv,fun p => (Reach.addr_wins W p).trans (y p),
    TreeGame.Challenge.coded_board_determined z bv⟩

theorem fixed_parameter (z : Brief824.Relative.choice M.toSets)
    (c : Brief824.code M.toSets q) (e : Brief824.real M.toSets r) :
    ∃ (side : Bool) (s : Fn M), Inside s ∧ ∀ p : Plays M, IU8111DC.follows (side = true) s p →
      (boardPayoff M q r p ↔ side = true) := by
  obtain ⟨W,v,_,t,u⟩ := param_board h z c e
  rcases u with w|w
  · obtain ⟨s,d,o⟩ := (wins_iff_empty ..).mp w
    refine ⟨true,s,d,fun p b => (t p).symm.trans ?_⟩
    have l : (true = true) = True := propext (iff_true_intro rfl)
    rw [l] at b ⊢
    exact not_not.mp fun n => o p ⟨b,n⟩
  · obtain ⟨s,d,o⟩ := (wins_iff_empty ..).mp w
    refine ⟨false,s,d,fun p b => (t p).symm.trans ?_⟩
    have l : (false = true) = False := propext (iff_false_intro Bool.false_ne_true)
    rw [l] at b ⊢
    exact not_not.mp fun n => o p ⟨b,n⟩
end IU824Pick

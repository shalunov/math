import IU225Meet
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

syntax "fairD" : tactic
macro_rules
 | `(tactic| fairD) => `(tactic| repeat' first
     | with_reducible apply budgetD | with_reducible apply coversD
     | with_reducible apply sampleV | with_reducible apply rowV
     | with_reducible apply realJoinV | wstep)

theorem finiteMeet (P : N M → Real M → Prop) (n : N M)
    (d : D (base M) (fun x => Full (fun r => ∀ i, i < asN M x → P i r)))
    (h : ∀ i, i < n → Full (P i)) :
    Full (fun r => ∀ i, i < n → P i r) := by
  have t (j : N M) : j ≤ n → Full (fun r => ∀ i, i < j → P i r) := by
    apply D.ind (r:=fun j => j ≤ n → Full (fun r => ∀ i, i < j → P i r)) _ _ _ j
    · apply D.imp _ d; fd
    · exact fun _ => (always M).mono fun _ _ _ v => (lt0 _ v).elim
    intro k ih u
    apply (meet (ih (.inr (Sle.mp u))) (h _ (Sle.mp u))).mono
    intro r w i hi
    rcases ltS.mp hi with rfl|e
    · exact w.2
    · exact w.1 i e
  exact t n (refl _)

theorem rosterBudget (k : N M) {l : M.obj} (e : ∀ i, val M l i = plus k (S i)) :
    Budget M.omega l k := by
  have lens (n i : N M) (hi : i < n) : val M l i ≤ plus k n := by
    rw [e]; exact monoR _ (Sle.mpr hi)
  have eq (n : N M) : S (cost M.omega l (plus k n) n) = powTwo (cut (plus k n) k) := by
    apply D.ind (r:=fun n => S (cost M.omega l (plus k n) n) =
      powTwo (cut (plus k n) k)) _ _ _ n
    · unfold cost powTwo Has; fx
    · rw [p0,costZ,(cut_le _ _).mpr (refl _),power0]; rfl
    intro i ih
    rw [costS,ite_eq_left (show Has M.omega i from i.ok),e,
        (cut_le _ _).mpr (refl _),power0,ps,scale _ _ (lens i),
        liftCut (leP _ _),powerS,← ih,twice,twice,show (1 : N M) = S 0 from rfl,ps,p0,ps,sp]
  exact fun n => ⟨_,leP _ _,lens n,by rw [← eq]; exact .inr (IU823FO.next _)⟩

theorem fullCone (z : Real M) : Full (fun r => ¬ TLe r z) := by
  intro k
  obtain ⟨l,e⟩ := code (M:=M) (f:=fun i => plus k (S i)) (by fd)
  obtain ⟨a,ha⟩ := (IU863.roster_internal (bitIn z)).repr
  let P := fun i => val M a i ≠ 0
  have p := collect_spec (M:=M) (P:=P) (by unfold P; fd)
  refine ⟨M.omega,l,collect M P,rosterBudget k (congrFun e),fun r bad => ?_⟩
  obtain ⟨i,h⟩ := IU863.roster_hit (not_not.mp bad)
  rw [ha] at h
  refine ⟨i,i.ok,fun j _ => ?_⟩
  rw [p]; unfold P; rw [← h]; unfold bit
  split
  next t => exact iff_of_true t nz
  next t => exact iff_of_false t (fun v => v rfl)

theorem rowCone (y : N M) (z : Real M) : Full (fun r => ¬ TLe (row r y) z) := by
  obtain ⟨g,e⟩ := code (M:=M) (f:=cp y) (by fd)
  have k : Inject M g := by unfold Inject; rw [e]; exact fun _ _ u => (cp_inj u).2
  refine transfer k ?_ (fullCone z)
  intro r t w
  have eq : row r y = t := Real.by_mem (fun i =>
    (row_spec r y i).trans (by unfold Reads at w; rw [e] at w; exact w _))
  rw [eq]; exact id

theorem fresh (n : N M) (z : Real M) :
    Full (fun r => ∀ i, i < n → ¬ TLe (row r i) z) := by
  apply finiteMeet (fun i r => ¬ TLe (row r i) z) n
  · unfold Full; fairD
  · exact fun i _ => rowCone i z

end IU225.Necessity

import IUAllRecords
import IUAllIteration

/-!
# The physical decoder evaluated in one extension

Only the bounded calculations use internal sets. The external numbering
appears in the comparison with the readout lemma, never as a parameter
of Separation or of the recursion that collects the outputs.
-/
set_option autoImplicit false
noncomputable section
namespace IU1081.Physical
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet IU1082 IU1082.Conventional
open IU1071Corrected
open InvariantsUniversality.JPCube (Cantor)
open scoped Classical

variable {M W : Z} (P : InternalForcing M) (e : ℕ → P.Conditions) (he : Function.Surjective e)
  (t : ℕ → GroundTable P) {n : ℕ} (T : Table n)

def tables (j : Slot n) : Z := (t (T j.1 j.2).1).val

theorem parameters (B : BoundedOps M) :
    tuple (points P e n) ∈ M ∧ tuple (tables P t T) ∈ M :=
  ⟨(tuple_iff B _).mpr fun i => P.down P.carrier_mem (e i.val).property,
   (tuple_iff B _).mpr fun j => (t (T j.1 j.2).1).property.1⟩

def pipe (j : ℕ) (x : ↥(Set.univ : Set Cantor)) := readTape P e (t j).val x.val

include he in
theorem child (a : Tag) (H : Set P.Conditions) (s : Fin 64) :
    borelChild (fun _ => Set.univ) (pipe P e t) T (tape P e a H) s =
      tape P e (T (observed P e a H) s).2
        (readTable P (tables P t T (observed P e a H,s)) H) := by
  let j := T (observed P e a H) s
  have h := borelChild_eq (fun _ => Set.univ) (pipe P e t) T
    a.1 j.2.1 a.2 j.2.2 (setTape P e H) s j.1 rfl (Set.mem_univ _)
  unfold pipe at h
  rw [readTape_setTape P e he] at h
  exact h

include he in
theorem internal (B : BoundedOps W)
    (hC : P.carrier ∈ W) (hK : tuple (points P e n) ∈ W) (hL : tuple (tables P t T) ∈ W)
    {G H : Set P.Conditions} (hG : filterSet P G ∈ W) (hH : filterSet P H ∈ W)
    (a b : Tag) :
    real (totalDecode (fun j => readTape P e (t j).val) T
      (tape P e a G,tape P e b H)) ∈ W := by
  obtain ⟨U,hU,power⟩ := B.power _ hC
  have g := (power _ hG).mpr (subset_filter P _)
  have h := (power _ hH).mpr (subset_filter P _)
  let tag : Index n → Tag
    | .inl false => a
    | .inl true => b
    | .inr (p,s) => (T p s).2
  have hS : states U ∈ W := B.prod (B.prod B.infinity B.infinity) hU
  let R := step U P.carrier (points P e n) (tables P t T) tag
  obtain ⟨u,hu,h0,hs⟩ := iterate B hS R (step_inside B hU hS hC hK hL tag)
    (start U tag) (start_inside B hU hS tag)
  have agreement (m : ℕ) (i j : Index n) (X Y : Set P.Conditions)
      (hx : filterSet P X ∈ U) (hy : filterSet P Y ∈ U) :
      pair (record P (tag i) X) (record P (tag j) Y) ∈ u m ↔
      borelQuery (fun _ => Set.univ) (pipe P e t) T m
        (tape P e (tag i) X,tape P e (tag j) Y) = true := by
    induction m generalizing i j X Y with
    | zero =>
      rw [h0 _ (record_mem P hx _) _ (record_mem P hy _)]
      exact start_iff P tag hx hy i j
    | succ m ih =>
      rw [hs m _ (record_mem P hx _) _ (record_mem P hy _),borelQuery]
      apply iff_of_eq
      apply congrArg (fun v => borelVote v = true)
      funext s
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff]
      dsimp only
      rw [child P e he t T, child P e he t T]

      let l : Slot n := (observed P e (tag i) X,s)
      let r : Slot n := (observed P e (tag j) Y,s)
      have nx := next_mem P B hU power hC ((tuple_iff B _).mp hL l) hx
      have ny := next_mem P B hU power hC ((tuple_iff B _).mp hL r) hy
      have left := step_iff P e B hU power hC hL tag s hx i
      have right := step_iff P e B hU power hC hL tag s hy j
      have eq := ih (.inr l) (.inr r) _ _ nx ny
      constructor
      · rintro ⟨v,_,w,_,hv,hw,hvw⟩
        rw [(left v).mp hv,(right w).mp hw] at hvw
        exact eq.mp hvw
      · intro yes
        exact ⟨_,record_mem P nx (tag (.inr l)),_,record_mem P ny (tag (.inr r)),
          (left _).mpr rfl,(right _).mpr rfl,eq.mpr yes⟩
  exact read_graph B u hu (B.transitive.mem_trans (record_mem P g a) hS)
    (B.transitive.mem_trans (record_mem P h b) hS) _
    (fun m => agreement m (.inl false) (.inl true) G H g h)

end IU1081.Physical

namespace IU1081
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet IU1082 IU1082.Conventional
open InvariantsUniversality.JPCube (Cantor)

theorem reduction_hits {M : Z} (P : InternalForcing M) (hM : ModelsGround M)
    [Countable P.Conditions] [Countable (GroundTable P)] (B : BoundedOps M)
    (bound : ∀ {G : Set P.Conditions}, Generic P G → BoundedOps (extension P G))
    (hu : Reduces turing P) (b : Cantor) :
    ∃ G, Generic P G ∧ real b ∈ extension P G := by
  obtain ⟨e,he,t,n,T,G,H,d,d',u,u',hG,hH,eq,read⟩ := successful P hM hu b
  obtain ⟨pts,tab⟩ := Physical.parameters P e t T B
  have checks := hM.checkFragment P
  have sub := ground_subset_extension P checks hG
  refine ⟨G,hG,?_⟩
  rw [← read]
  exact Physical.internal P e he t T (bound hG) (sub P.carrier_mem) (sub pts) (sub tab)
    (filterSet_mem_extension P checks hG)
    (filterSet_mem_of_sameExtension P checks hH eq) (d,u) (d',u')

end IU1081

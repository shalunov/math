module
public import SuccessiveRootsRecordedRecursionExact

@[expose] public section
universe u v
namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
open InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
noncomputable section

variable {S : Type u} [AddCommGroup S] {D : Type v} [AddCommGroup D] {j : ℕ}

def chooseStage (p : Fin j → Packet S) : ℕ := Finset.univ.sup (fun i => (p i).1)

omit [AddCommGroup S] in
theorem chooseStage_le (p : Fin j → Packet S) (i : Fin j) : (p i).1 ≤ chooseStage p :=
  Finset.le_sup (f:=fun i => (p i).1) (Finset.mem_univ i)

def packetStage {n : ℕ} (p : Fin j → Packet S) (h : ∀ i, (p i).1 ≤ n) (i : Fin j) : Stage S :=
  stageMap S (p i).1 n (h i) (p i).2

theorem packetStage_read {n : ℕ} (p : Fin j → Packet S) (h : ∀ i, (p i).1 ≤ n) (i : Fin j) :
    fromStage S n (packetStage p h i) = packetValue (p i) :=
  fromStage_later (h i) (p i).2

def normalPackets (a : Fin j → H S) : Fin j → Packet S := fun i => (normalEquiv (a i)).val

theorem normalPackets_read (a : Fin j → H S) (i : Fin j) :
    packetValue (normalPackets a i) = a i := normalEquiv_value (a i)

def gluedFunction (f : ℕ → Table (Stage S) j D) (a : Fin j → H S) : D :=
  f (chooseStage (normalPackets a)) (packetStage (normalPackets a) (chooseStage_le (normalPackets a)))

def CompatibleTables (f : ℕ → Table (Stage S) j D) : Prop :=
  ∀ n a, f (n+1) (fun i => nextStage S n (a i)) = f n a

theorem compatibleTables_after (f : ℕ → Table (Stage S) j D) (h : CompatibleTables f)
    (n k : ℕ) (a : Fin j → Stage S) : f (n+k) (fun i => advanceSteps S n k (a i)) = f n a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [advanceSteps,AddMonoidHom.comp_apply]
    rw [← Nat.add_assoc,h,ih]

theorem compatibleTables_stageMap (f : ℕ → Table (Stage S) j D) (h : CompatibleTables f)
    {n k : ℕ} (e : n ≤ k) (a : Fin j → Stage S) :
    f k (fun i => stageMap S n k e (a i)) = f n a := by
  have hh := compatibleTables_after f h n (k-n) a
  rw [Nat.add_sub_of_le e] at hh
  exact hh

theorem gluedFunction_at (f : ℕ → Table (Stage S) j D) (h : CompatibleTables f)
    (n : ℕ) (a : Fin j → Stage S) : gluedFunction f (fun i => fromStage S n (a i)) = f n a := by
  let z (i : Fin j) := fromStage S n (a i)
  let p := normalPackets z
  let m := chooseStage p
  let u := max n m
  let v := packetStage p (chooseStage_le p)
  have he : (fun i => stageMap S m u (le_max_right n m) (v i)) =
      (fun i => stageMap S n u (le_max_left n m) (a i)) := by
    funext i
    apply fromStage_injective S u
    rw [fromStage_later,fromStage_later]
    exact (packetStage_read p (chooseStage_le p) i).trans (normalPackets_read z i)
  change f m v = f n a
  rw [← compatibleTables_stageMap f h (le_max_right n m) v,he,
    compatibleTables_stageMap f h (le_max_left n m) a]

theorem stage_representation (a : Fin j → H S) (x y : H S) :
    ∃ (n : ℕ) (b : Fin j → Stage S) (u v : Stage S),
      (∀ i, fromStage S n (b i)=a i) ∧ fromStage S n u=x ∧ fromStage S n v=y := by
  let p := normalPackets a
  let px := (normalEquiv x).val
  let py := (normalEquiv y).val
  let n := max (chooseStage p) (max px.1 py.1)
  have hx : px.1 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hy : py.1 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hp (i : Fin j) : (p i).1 ≤ n := (chooseStage_le p i).trans (le_max_left _ _)
  refine ⟨n,packetStage p hp,
    stageMap S _ _ hx px.2,stageMap S _ _ hy py.2,fun i => ?_,?_,?_⟩
  · exact (packetStage_read p _ i).trans (normalPackets_read a i)
  · exact (fromStage_later hx px.2).trans (normalEquiv_value x)
  · exact (fromStage_later hy py.2).trans (normalEquiv_value y)

theorem stage_updates {n : ℕ} (b : Fin j → Stage S) (i : Fin j) (t : Stage S) :
    Function.update (fun k => fromStage S n (b k)) i (fromStage S n t) =
      fun k => fromStage S n (Function.update b i t k) := by
  classical
  funext k
  by_cases e : k=i
  · subst k; simp
  · simp [Function.update_of_ne e]

def gluedTable (f : ℕ → Table (Stage S) j D) (h : CompatibleTables f) : Table (H S) j D :=
  MultilinearMap.mk' (gluedFunction f)
    (fun a i x y => by
      obtain ⟨n,b,u,v,hb,hu,hv⟩ := stage_representation a x y
      have e : a = fun k => fromStage S n (b k) := (funext hb).symm
      rw [e,← hu,← hv,← map_add,stage_updates,stage_updates,stage_updates,
        gluedFunction_at f h,gluedFunction_at f h,gluedFunction_at f h]
      exact (f n).map_update_add b i u v)
    (fun a i c x => by
      obtain ⟨n,b,u,_,hb,hu,_⟩ := stage_representation a x 0
      have e : a = fun k => fromStage S n (b k) := (funext hb).symm
      rw [e,← hu,← map_zsmul,stage_updates,stage_updates,gluedFunction_at f h,gluedFunction_at f h]
      exact (f n).map_update_smul b i c u)

theorem gluedTable_at (f : ℕ → Table (Stage S) j D) (h : CompatibleTables f)
    (n : ℕ) (a : Fin j → Stage S) :
    gluedTable f h (fun i => fromStage S n (a i)) = f n a := gluedFunction_at f h n a

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.gluedTable_at

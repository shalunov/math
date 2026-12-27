import IU13BAbsolute

/-! Graphs of computations on finite strings, including the evaluation of
a clopen table on a coded cylinder. -/
noncomputable section
namespace IU13B.Arith
open IU13B.First.Ground IUActualGroundForcing IU13B.Tables IU13B.Numeric ZFSet Primrec

def machine (f : ℕ → ℕ) : Z := range fun i => pair (digit i) (digit (f i))

theorem machine_iff (f : ℕ → ℕ) (i j : ℕ) :
    pair (digit i) (digit j) ∈ machine f ↔ f i = j := by
  constructor
  · intro h
    obtain ⟨k,w⟩ := mem_range.mp h
    obtain ⟨u,v⟩ := pair_inj.mp w
    obtain rfl := digit_inj u
    exact digit_inj v
  · rintro rfl
    exact mem_range.mpr ⟨i,rfl⟩

theorem machine_mem (s : Ground) (sep : Separates s.M) (rep : Replaces s.M)
    {f : ℕ → ℕ} (h : Primrec f) : machine f ∈ s.M := by
  have triv : PrimrecPred (fun n : ℕ => n = n) := Primrec.eq.comp Primrec.id Primrec.id
  apply image s sep rep triv ((digits s Primrec.id).pair (digits s h))
  intro z
  simp [machine,mem_range]

def execution (k : ℕ) := result k.unpair.1 k.unpair.2.unpair.1 k.unpair.2.unpair.2

theorem execution_PR : Primrec execution :=
  result_PR (fst.comp unpair) (fst.comp (unpair.comp (snd.comp unpair)))
    (snd.comp (unpair.comp (snd.comp unpair)))

theorem execution_abs {M : Z} (P : InternalForcing M) (B : ModelsGround M)
    (U : SequenceFragment M) (sep : Separates M) (rep : Replaces M)
    {G : Set P.Conditions} (hg : Generic P G) :
    Readback P G (machine len) ∧ Readback P G (machine span) ∧
    Readback P G (machine execution) ∧
    ∀ (t : Stem) (n x y : ℕ), n < t.len →
      (pair (digit (Nat.pair (number t) (Nat.pair n x))) (digit y) ∈
        val P G (checkName P (machine execution)) ↔ (t.pad n (sample x)).val = y) := by
  let s : Ground := ⟨M,P,B,U⟩
  refine ⟨readback P B hg (machine_mem s sep rep len_PR),
      readback P B hg (machine_mem s sep rep span_PR),
      readback P B hg (machine_mem s sep rep execution_PR),?_⟩
  intro t n x y k
  rw [val_checkName P G hg.nonempty,machine_iff]
  simp only [execution,Nat.unpair_pair,result_number t n x k]

end IU13B.Arith

import E2Fit

/-! An arithmetic replacement for the auxiliary single-prime factorization.
The estimates from Scale below are numerical targets, not separation lemmas.
The only newly assembled Words witness is a one-stage balanced input. -/
noncomputable section
namespace ToralAbC.Nested.Budget
open Plan Scale

def Targets (n : ℕ) :=
  4*R n < prime n ∧ 40*prime n*debt n ≤ R (n+1) ∧
  7*debt n ≤ R n ∧ E n < E (n+1) ∧
  max (10*R (n+1)) (Fintype.card (Word Bits (n+1))) < 2^E (n+1) ∧
  4*R (n+1) < prime (n+1) ∧ 40^2*prime (n+1)*prime n*debt n < R (n+2)

theorem targets (n : ℕ) : Targets n := by
  rw [Targets, history_count]
  exact separation_parameters n

def OldPath (B : Book Bits) (e : Tolerances) :=
  let Z := chosen.book B
  let U := chosen.frame B e 1
  let G := Z.path e
  Worked Z e 0 chosen.first (windowExponent 0) 5 ∧
  Worked Z e 1 (chosen.S U.a) (windowExponent 1) secondV ∧
  (Scale.p 1)^2*(Scale.p 2)^2 ∣ countAt Z e 1 ∧
  4*R 2^2+2 ≤ (G.ell e 0).val ∧
  max (4*R 3^2) (9*(G.ell e 0).val^2)+2 ≤ (G.ell e 1).val

theorem old_path (B : Book Bits) (e : Tolerances) : OldPath B e :=
  ⟨first_worked B e,second_worked B e,carries_first_square B e,chosen.late_bounds B e⟩

def PacketResult {ι : Type} [Fintype ι] (F : Packet ι) :=
  F.Law ∧
  (∀ (B : Book Bits) (e : Tolerances),
    ((B.path e).phase e F.n).a = F.a →
    ((B.path e).phase e F.n).s.val = 2^F.b →
    (B.entry e F.n).c.val = F.c →
    Stage B e F.n F.b F.A ∧ ((B.path e).step e F.n).k.val = F.k ∧
    countAt B e F.n = multiplicity F.n F.a F.b F.A) ∧
  (∀ (U : Phase Bits F.n) (e : Tolerances), U.a = F.a → U.s.val = 2^F.b →
    ∀ (ratio : Pos), Even (U.s.val*ratio.val) →
    ∃ W : Words Bits F.n U.a U.s, W.ratio = ratio ∧ F.Fit U e W ∧
      W.lower = F.lower U ∧ W.divisor.val = 1 ∧
      ∃ l : Pos, F.lower U ≤ l.val ∧ (Instruction.move U W.instruction e).PowerChoice e l)

theorem packet_result {ι : Type} [Fintype ι] (F : Packet ι) : PacketResult F :=
  ⟨F.law,fun B e => F.book_fit e B,F.single_stage⟩

def Observations (n b : ℕ) (U : Phase Bits n) (d : Word Bits (n+1) → Demand)
    (e : Tolerances) :=
  let F := histories n b (4*E n-1) (4*E n) (by have := E_three n;omega) U d
  F.Law ∧ (∀ W : Words Bits n U.a U.s, W.c.val = F.c → F.Fit U e W) ∧
  (∃ W : Words Bits n U.a U.s, F.Fit U e W ∧
      ∃ l : Pos, F.lower U ≤ l.val ∧ (Instruction.move U W.instruction e).PowerChoice e l)

theorem inherited_denominator :
    (∀ (B : Book Bits) (e : Tolerances) (n b A : ℕ),
      Certificate n b A ((B.path e).phase e n).s.val (B.entry e n).c.val →
      Stage B e n b A) ∧
    (∀ n, Targets n) ∧ (∀ B e, OldPath B e) ∧
    (∀ (ι : Type) [Fintype ι] (F : Packet ι), PacketResult F) ∧
    (∀ n b (U : Phase Bits n), U.s.val = 2^b →
      ∀ d e, Observations n b U d e) ∧
    (∀ e, Power.Law e) :=
  ⟨fun B e _ _ _ => stage B e,targets,old_path,fun _ _ => packet_result,
    fun n _ U hs d e => history_fit (v := 4*E n-1) (w := 4*E n)
      (by have := E_three n;omega) U hs d e,Power.law⟩

end ToralAbC.Nested.Budget

import RR.Compiler
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace RR.Compiler

theorem forest (r : Expr) (w : List ℕ) (h : run (tag r) w ≠ []) :
    ∃ l : List Expr, w = l.flatMap codeWord ∧
      run (tag r) w = l.map (readTag r) ++ [0] := by
  induction w with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons k w ih =>
    change step (tag r) k (run (tag r) w) ≠ [] at h
    have ht : run (tag r) w ≠ [] := by intro f; rw [f] at h; exact h rfl
    obtain ⟨l,e,u⟩ := ih ht
    change ∃ l : List Expr, k :: w = l.flatMap codeWord ∧
      step (tag r) k (run (tag r) w) = l.map (readTag r) ++ [0]
    rw [u,e]
    rw [u] at h
    match k with
    | 0 => exact ⟨.zero :: l,rfl,by simp [step,readTag,substOracle,tag]⟩
    | 1 => exact ⟨.succ :: l,rfl,by simp [step,readTag,substOracle,tag]⟩
    | 2 => exact ⟨.left :: l,rfl,by simp [step,readTag,substOracle,tag]⟩
    | 3 => exact ⟨.right :: l,rfl,by simp [step,readTag,substOracle,tag]⟩
    | 4 => exact ⟨.oracle :: l,rfl,by simp [step,readTag,substOracle]⟩
    | 5 =>
      match l with
      | [] | [_] => exact False.elim (h rfl)
      | a::b::t => exact ⟨.pair a b :: t,by simp [codeWord],by simp [step,readTag,substOracle,tag]⟩
    | 6 =>
      match l with
      | [] | [_] => exact False.elim (h rfl)
      | a::b::t => exact ⟨.comp a b :: t,by simp [codeWord],by simp [step,readTag,substOracle,tag]⟩
    | 7 =>
      match l with
      | [] | [_] => exact False.elim (h rfl)
      | a::b::t => exact ⟨.prim a b :: t,by simp [codeWord],by simp [step,readTag,substOracle,tag]⟩
    | 8 =>
      match l with
      | [] => exact False.elim (h rfl)
      | a::t => exact ⟨.mu a :: t,rfl,by simp [step,readTag,substOracle,tag]⟩
    | n+9 =>
      have f : ¬ n+9 < 5 := by omega
      have g : ¬ n+9 < 8 := by omega
      have p : n+9 ≠ 8 := by omega
      simp [step,f,g,p] at h

theorem translate_exact (n : ℕ) (r : Expr) :
    translate n (tag r) = tag (substOracle (exprAt n) r) := by
  let w := (Encodable.decode (α:=List ℕ) n).getD []
  by_cases good : ∃ c, w = codeWord c
  · obtain ⟨c,h⟩ := good
    have hn : exprAt n = c := by
      have u := parse_codeWord c [] _ (codeHeight_le_length c)
      rw [List.append_nil] at u
      change (match parse w.length w with | some (d,[]) => d | _ => .zero) = _
      rw [h,u]
    have g : run (tag r) w = [readTag r c,0] := by
      rw [h]
      exact push r c []
    rw [hn]
    change (if (run (tag r) w).length = 2 then (run (tag r) w).headI else tag .zero) = _
    rw [g]
    rfl
  have hn : exprAt n = .zero := by
    change (match parse w.length w with | some (d,[]) => d | _ => .zero) = _
    split
    · rename_i d h
      exact False.elim (good ⟨d,by simpa using parse_sound h⟩)
    rfl
  have t : (run (tag r) w).length ≠ 2 := by
    intro h
    obtain ⟨l,e,u⟩ := forest r w (by intro p; simp [p] at h)
    rw [u] at h
    rcases l with _ | ⟨a,_ | ⟨b,t⟩⟩
    · simp at h
    · exact good ⟨a,by simpa using e⟩
    simp at h
  rw [hn]
  exact ite_eq_right t

theorem subst_assoc (c a b : Expr) :
    substOracle (substOracle c a) b = substOracle c (substOracle a b) := by
  induction c <;> simp_all [substOracle]

theorem subst_id (c : Expr) : substOracle c .oracle = c := by
  induction c <;> simp_all [substOracle]

def advance (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = 0 then p else ((p.1-1).unpair.2,translate (p.1-1).unpair.1 p.2)

theorem advance_pr : Primrec advance := by
  have u : Primrec (fun p : ℕ × ℕ => (p.1-1).unpair) :=
    Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.fst (.const 1))
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (.const 0)) .id
    ((Primrec.snd.comp u).pair (translate_pr.comp (Primrec.fst.comp u) Primrec.snd))

theorem walk (n k : ℕ) (r : Expr) (h : k ≤ n) :
    (advance^[n]) (k,tag r) = (0,tag (substOracle (stack k) r)) := by
  induction n generalizing k r with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    rw [stack]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases k with
    | zero => exact ih 0 r (Nat.zero_le _)
    | succ k =>
      change (advance^[n]) (k.unpair.2,translate k.unpair.1 (tag r)) = _
      rw [translate_exact,ih _ _ ((Nat.unpair_right_le k).trans (Nat.le_of_succ_le_succ h)),
        stack,subst_assoc]

theorem stack_pr : Primrec (fun n => tag (stack n)) := by
  have t : Primrec (fun n : ℕ => (advance^[n]) (n,tag .oracle)) := by
    have d := Primrec.nat_rec' (h:=fun (_ : ℕ) (p : ℕ × ℕ × ℕ) => advance p.2)
      Primrec.id (Primrec.id.pair (Primrec.const (tag .oracle)))
      (Primrec.to₂ (advance_pr.comp (Primrec.snd.comp Primrec.snd)))
    apply d.of_eq
    intro n
    simp only [id]
    generalize (n,tag Expr.oracle) = p
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg advance ih).trans (Function.iterate_succ_apply' _ _ _).symm
  exact (Primrec.snd.comp t).of_eq fun n => by rw [walk n n _ le_rfl,subst_id]

end RR.Compiler

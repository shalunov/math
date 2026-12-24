import IUMarkedSoleckiBankStock

namespace InvariantsUniversality.MarkedFreeze.Solecki
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

theorem bitJoin_assoc (a b c : Cantor) : bitJoin (bitJoin a b) c=bitJoin a (bitJoin b c) := by
  funext i
  exact Bool.or_assoc _ _ _
theorem bitJoin_zero_left (a : Cantor) : bitJoin (fun _=>false) a=a := rfl

variable {I : BorelNatIdeal} (D : DyadicBank I)
structure Token where
  level : ℕ
  word : Cantor
  member : word∈D.cells level

def dyadic (n : ℕ) : ℝ := (1/2:ℝ)^n
theorem dyadic_pos (n : ℕ) : 0<dyadic n := by unfold dyadic; positivity
theorem dyadic_antitone : Antitone dyadic := by
  intro n m hnm
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm
theorem dyadic_twice (n : ℕ) : 2*dyadic (n+1)=dyadic n := by simp [dyadic,pow_succ]; ring

def Token.weight (t : Token D) : ℝ := dyadic t.level
def coverCost (L : List (Token D)) : ℝ := (L.map (Token.weight D)).sum
def coverWord : List (Token D) → Cantor
  | [] => fun _=>false
  | t::L => bitJoin t.word (coverWord L)

@[simp] theorem coverCost_nil : coverCost D []=0 := rfl
@[simp] theorem coverCost_cons (t : Token D) (L : List (Token D)) :
    coverCost D (t::L)=t.weight D+coverCost D L := rfl
theorem coverCost_append (L Q : List (Token D)) :
    coverCost D (L++Q)=coverCost D L+coverCost D Q := by
  simp [coverCost,List.sum_append]
theorem coverCost_nonneg (L : List (Token D)) : 0≤coverCost D L := by
  induction L with
  | nil => exact le_rfl
  | cons t L ih => exact add_nonneg (dyadic_pos _).le ih
@[simp] theorem coverWord_nil : coverWord D []=(fun _=>false) := rfl
@[simp] theorem coverWord_cons (t : Token D) (L : List (Token D)) :
    coverWord D (t::L)=bitJoin t.word (coverWord D L) := rfl
theorem coverWord_append (L Q : List (Token D)) :
    coverWord D (L++Q)=bitJoin (coverWord D L) (coverWord D Q) := by
  induction L with
  | nil => rw [List.nil_append,coverWord_nil,bitJoin_zero_left]
  | cons t L ih => simp only [List.cons_append,coverWord_cons,ih,bitJoin_assoc]

private theorem split_budget (L : List (Token D)) {a : ℝ} (ha : 0<a) (hl : L≠[]) :
    ∃ (P : List (Token D)) (t : Token D) (Q : List (Token D)),L=P++t::Q ∧ coverCost D P<a ∧
      (Q=[] ∨ a≤coverCost D P+t.weight D) := by
  induction L generalizing a with
  | nil => exact (hl rfl).elim
  | cons t L ih =>
    by_cases hW : a≤t.weight D
    · exact ⟨[],t,L,rfl,ha,Or.inr (by simpa using hW)⟩
    · by_cases hL : L=[]
      · exact ⟨[],t,L,rfl,ha,Or.inl hL⟩
      · obtain ⟨P,b,Q,hEq,hP,hQ⟩ := ih (a:=a-t.weight D) (by linarith) hL
        refine ⟨t::P,b,Q,by rw [hEq]; rfl,?_ ,?_⟩
        · rw [coverCost_cons]
          linarith
        · rcases hQ with hQ|hQ
          · exact Or.inl hQ
          · rw [coverCost_cons]
            exact Or.inr (by linarith)

private theorem zeroWord_in_bank (n : ℕ) : (fun _=>false)∈D.cells n := by
  obtain ⟨j,h⟩ := (D.big n).2.2 ∅ (I.finite _ finite_empty)
  have he : encodeSet (∅∩Ici j)=(fun _=>false) := by funext i; simp [encodeSet]
  rwa [he] at h

theorem tiny_cover_in_bank (n : ℕ) (L : List (Token D))
    (hL : coverCost D L<dyadic n) : coverWord D L∈D.cells n := by
  generalize hk : L.length=k
  induction k using Nat.strong_induction_on generalizing L n with
  | h k ih =>
    by_cases hn : L=[]
    · subst L
      exact zeroWord_in_bank D n
    · obtain ⟨P,t,Q,he,hP,hQ⟩ := split_budget D L (dyadic_pos (n+1)) hn
      have hCost : coverCost D P + (t.weight D + coverCost D Q) < dyadic n := by
        simpa only [he,coverCost_append,coverCost_cons] using hL
      have hTwice := dyadic_twice n
      have hQ' : coverCost D Q<dyadic (n+1) := by
        rcases hQ with hQ|hQ
        · simpa [hQ] using dyadic_pos (n+1)
        · linarith
      have hPLen : P.length<k := by rw [←hk,he,List.length_append,List.length_cons]; omega
      have hQLen : Q.length<k := by rw [←hk,he,List.length_append,List.length_cons]; omega
      have hA := ih P.length hPLen (n+1) P hP rfl
      have hB := ih Q.length hQLen (n+1) Q hQ' rfl
      have hT : n+1≤t.level := by
        by_contra! ht
        have hw := dyadic_antitone (Nat.le_of_lt_succ ht)
        change dyadic n ≤ t.weight D at hw
        linarith [coverCost_nonneg D P,coverCost_nonneg D Q]
      have hm := D.triple n _ hA _ (D.descending hT t.member) _ hB
      simpa only [he,coverWord_append,coverWord_cons,bitJoin_assoc] using hm

end
end InvariantsUniversality.MarkedFreeze.Solecki

#print axioms InvariantsUniversality.MarkedFreeze.Solecki.tiny_cover_in_bank

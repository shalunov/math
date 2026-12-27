import IU883PrefixMachine
open IU16410 IU823FO IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU883.Causal
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {a b : Γ → Real M}
variable {x y u v z : Real M} {n m L : N M}

def MatchAt (x y u v : Real M) (n : N M) :=
  flag x y n = flag u v n ∧ payload x y n = payload u v n
def SamePair (x y u v : Real M) :=
  (E0 x u ∧ E0 y v) ∨ (E0 x v ∧ E0 y u)

theorem shared {B : N M} (h : ¬ E0 x y) :
    ∃ n, B < n ∧ bit x n ≠ bit y n ∧ ∀ j, B < j → j < n → bit x j = bit y j := by
  let p := fun i => B < i ∧ bit x i ≠ bit y i
  have t : ∃ i, p i := by
    apply byContradiction
    intro g
    exact h ⟨S B,fun i l => byContradiction (fun a => g ⟨i,Sle.mp l,a⟩)⟩
  obtain ⟨i,⟨l,k⟩,e⟩ := Machine.least (P:=p) (by unfold p; histFO) t
  exact ⟨i,l,k,fun j r s => byContradiction (fun a => e j s ⟨r,a⟩)⟩

theorem after_edit (p : ∀ j, n ≤ j → bit x j = bit u j)
    (q : ∀ j, n ≤ j → bit y j = bit v j)
    (h : bit x n ≠ bit y n) (i : N M) (l : n < i) :
    memory x y i = memory u v i := by
  apply D.ind (r:=fun j => n < j → memory x y j = memory u v j) _ _ _ i l
  · histFO
  · exact fun b => (lt0 n b).elim
  · intro j ih k
    have r := ltS.mp k
    rw [update,update,← p _ r,← q _ r]
    rcases r with rfl|t
    · rw [ite_eq_right h,ite_eq_right h]
    · rw [ih t]

theorem high_parts (h : ev n ≤ S (ev m)) : n ≤ m :=
  (total n m).resolve_right fun p => nlt h (evlt p)

theorem from_symbols (h : ∀ i, n ≤ i → MatchAt x y u v i) :
    ∀ k, ev n ≤ k → bit (encode x y) k = bit (encode u v) k := by
  intro k l
  rcases parity k with ⟨i,rfl|rfl⟩
  · rw [read_flag,read_flag]
    exact (h _ (high_parts (ll l (.inr (next _))))).1
  · rw [read_payload,read_payload]
    exact (h _ (high_parts l)).2

/-- At the first shared disagreement strictly beyond the edit bound,
the state is overwritten in both runs. Only subsequent symbols are asserted equal. -/
theorem resync {B : N M} (h : ¬ E0 x y)
    (p : ∀ i, B ≤ i → bit x i = bit u i) (q : ∀ i, B ≤ i → bit y i = bit v i) :
    ∃ n, B < n ∧ bit x n ≠ bit y n ∧ bit u n ≠ bit v n ∧
      (∀ j, B < j → j < n → bit x j = bit y j) ∧
      ∀ k, ev (S n) ≤ k → bit (encode x y) k = bit (encode u v) k := by
  obtain ⟨i,l,k,e⟩ := shared (B:=B) h
  have a : ∀ j, i ≤ j → bit x j = bit u j := fun j t => p _ (ll (.inr l) t)
  have b : ∀ j, i ≤ j → bit y j = bit v j := fun j t => q _ (ll (.inr l) t)
  refine ⟨i,l,k,by rwa [← a i (refl _),← b i (refl _)],e,from_symbols ?_⟩
  intro j t
  have f := Sle.mp t
  unfold MatchAt flag payload
  rw [after_edit a b k _ f,a _ (.inr f),b _ (.inr f)]
  exact ⟨rfl,rfl⟩

theorem finite_edit (p : E0 x u) (q : E0 y v) : E0 (encode x y) (encode u v) := by
  obtain ⟨b,h⟩ := p
  obtain ⟨c,g⟩ := q
  have a : ∀ i, plus b c ≤ i → bit x i = bit u i := fun i l => h _ (ll (leP _ _) l)
  have r : ∀ i, plus b c ≤ i → bit y i = bit v i := fun i l => g _ (ll (leQ _ _) l)
  by_cases d : E0 x y
  · obtain ⟨n,s⟩ := d
    refine ⟨ev (plus (plus b c) n),from_symbols ?_⟩
    intro i l
    have t := ll (leP _ _) l
    have k := s i (ll (leQ _ _) l)
    unfold MatchAt flag payload emit
    rw [← a _ t,← r _ t,ite_eq_left k,ite_eq_left k,ite_eq_left k]
    exact ⟨rfl,rfl⟩
  · obtain ⟨n,_,_,_,_,f⟩ := resync d a r
    exact ⟨_,f⟩

theorem same_flag (h : MatchAt x y u v n) : bit x n = bit y n ↔ bit u n = bit v n := by
  have f := h.1
  unfold flag at f
  by_cases i : bit x n = bit y n <;> by_cases j : bit u n = bit v n <;>
    simp [i,j,nz,Ne.symm nz] at f ⊢

theorem same_common (h : MatchAt x y u v n) (e : bit x n = bit y n) :
    bit x n = bit u n ∧ bit y n = bit v n := by
  have p := h.2
  have f := (same_flag h).mp e
  unfold payload emit at p
  rw [ite_eq_left e,ite_eq_left f] at p
  exact ⟨p,e.symm.trans (p.trans f)⟩

theorem right_eq (p : bit x n ≠ bit y n) (q : bit u n ≠ bit v n) (e : bit x n = bit u n) :
    bit y n = bit v n := by
  rcases opposite p with ⟨a,b⟩|⟨a,b⟩ <;> rcases opposite q with ⟨c,d⟩|⟨c,d⟩ <;>
    simp [a,b,c,d,nz,Ne.symm nz] at e ⊢

theorem recovered (h : MatchAt x y u v n) (e : memory x y n = memory u v n)
    (k : memory x y n ≠ 0) : bit x n = bit u n ∧ bit y n = bit v n := by
  by_cases p : bit x n = bit y n
  · exact same_common h p
  have q : bit u n ≠ bit v n := fun t => p ((same_flag h).mpr t)
  have r := h.2
  unfold payload emit at r
  rw [ite_eq_right p,ite_eq_right q,← e,ite_eq_right k,ite_eq_right k] at r
  have l := congrArg (fun a => bx a (pred (memory x y n))) r
  simp only [bxlaw,bit_bool] at l
  exact ⟨l,right_eq p q l⟩


/-- Once oriented at a common flagged symbol, the two memories remain
equal and occupied on the whole internal tail, through all gaps between flags. -/
theorem propagate (h : ∀ i, n ≤ i → MatchAt x y u v i)
    (p : bit x n ≠ bit y n) (e : bit x n = bit u n)
    (i : N M) (l : n < i) :
    memory x y i = memory u v i ∧ memory x y i ≠ 0 := by
  apply D.ind (r:=fun j => n < j → memory x y j = memory u v j ∧ memory x y j ≠ 0)
    _ _ _ i l
  · histFO
  · exact fun b => (lt0 n b).elim
  · intro j ih t
    rcases ltS.mp t with rfl|g
    · have q : bit u n ≠ bit v n := fun a => p ((same_flag (h n (refl _))).mpr a)
      rw [update,update,ite_eq_right p,ite_eq_right q,e]
      exact ⟨rfl,sn _⟩
    · obtain ⟨a,b⟩ := ih g
      obtain ⟨r,s⟩ := recovered (h _ (.inr g)) a b
      rw [update,update,← r,← s,← a]
      split
      · exact ⟨rfl,b⟩
      · exact ⟨rfl,sn _⟩

theorem oriented (h : ∀ i, n ≤ i → MatchAt x y u v i)
    (p : bit x n ≠ bit y n) (e : bit x n = bit u n) :
    E0 x u ∧ E0 y v := by
  have r (i) (t : S n ≤ i) : bit x i = bit u i ∧ bit y i = bit v i := by
    obtain ⟨a,b⟩ := propagate h p e i (Sle.mp t)
    exact recovered (h i (.inr (Sle.mp t))) a b
  exact ⟨⟨S n,fun i l => (r i l).1⟩,⟨S n,fun i l => (r i l).2⟩⟩

theorem tail_symbols (h : ∀ k, L ≤ k → bit (encode x y) k = bit (encode u v) k)
    (i : N M) (l : L ≤ i) : MatchAt x y u v i := by
  have a : L ≤ ev i := ll l (leP _ _)
  have e := h _ a
  have f := h _ (ll a (.inr (next _)))
  rw [read_flag,read_flag] at e
  rw [read_payload,read_payload] at f
  exact ⟨e,f⟩

theorem converse (e : E0 (encode x y) (encode u v)) : SamePair x y u v := by
  obtain ⟨B,h⟩ := e
  by_cases p : E0 x y
  · obtain ⟨n,g⟩ := p
    have s (i) (l : plus B n ≤ i) := same_common
      (tail_symbols h i (ll (leP B n) l)) (g i (ll (leQ B n) l))
    exact .inl ⟨⟨_,fun i l => (s i l).1⟩,⟨_,fun i l => (s i l).2⟩⟩
  obtain ⟨j,t,k,_⟩ := shared (B:=B) p
  have r : ∀ i, j ≤ i → MatchAt x y u v i :=
    fun i l => tail_symbols h i (ll (.inr t) l)
  by_cases a : bit x j = bit u j
  · exact .inl (oriented r k a)
  have f : bit u j ≠ bit v j := fun d => k ((same_flag (r _ (refl _))).mpr d)
  have b : bit x j = bit v j := by
    rcases opposite f with ⟨l,m⟩|⟨l,m⟩ <;> rcases binary x j with g|g <;>
      simp [l,m,g] at a ⊢
  rw [transpose u v] at h
  exact .inr (oriented (fun i l => tail_symbols h i (ll (.inr t) l)) k b)

/-- The equivalence also covers rows with only finitely many disagreements. -/
theorem reduction (x y u v : Real M) :
    E0 (encode x y) (encode u v) ↔ SamePair x y u v := by
  refine ⟨converse,?_⟩
  rintro (⟨a,b⟩|⟨a,b⟩)
  · exact finite_edit a b
  · rw [transpose u v]; exact finite_edit a b

end IU883.Causal

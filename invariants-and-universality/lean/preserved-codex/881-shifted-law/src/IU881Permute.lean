import IU881Reduction
/-! Extend a prescribed matching on the two visible prefixes to a permutation
of that one internal finite level. The matching need not be surjective. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v : M.obj} {k n m l : N M}

def edge (R : M.obj) (i j : N M) := M.mem (M.ordered i.v j.v) R

def partialBij (M : Model.{u}) (R : M.obj) :=
  (∀ i j l : N M, edge R i j → edge R i l → j = l) ∧
  (∀ i j l : N M, edge R i l → edge R j l → i = j)

def perm (P : M.obj) (n : N M) :=
  (∀ i, i < n → val M P i < n) ∧
  (∀ i j, i < n → j < n → val M P i = val M P j → i = j) ∧
  ∀ j, j < n → ∃ i, i < n ∧ val M P i = j

def agrees (R P : M.obj) (n m : N M) :=
  ∀ i j, i < m → j < n → edge R i j → val M P i = j

def exch (a b i : N M) := if i = a then b else if i = b then a else i

theorem exch_inv (a b j : N M) : exch a b (exch a b j) = j := by
  by_cases e : j = a
  · subst j; by_cases h : b = a <;> simp [exch,h]
  by_cases h : j = b
  · subst j; simp [exch,e]
  simp [exch,e,h]

theorem exch_lt {a b i : N M} (ha : a < n) (hb : b < n) (hi : i < n) :
    exch a b i < n := by
  unfold exch; split; · exact hb
  split <;> assumption

theorem implement (P : M.obj) (a b : N M) :
    ∃ Q, ∀ i : N M, val M Q i = exch a b (val M P i) := by
  have t : Inside (fun i => exch a b (val M P i)) := by
    apply graph_exists; unfold exch; fd
  obtain ⟨Q,q⟩ := t
  exact ⟨Q,q.val_eq⟩

theorem perm_insert (hr : partialBij M R) (p : perm P n) (a : agrees R P n m)
    (hm : m < n) : ∃ Q, perm Q n ∧ agrees R Q n (S m) := by
  by_cases e : ∃ j, j < n ∧ edge R m j
  · obtain ⟨j,hj,h⟩ := e
    let b := val M P m
    obtain ⟨Q,q⟩ := implement P b j
    have hb : b < n := p.1 _ hm
    refine ⟨Q,⟨fun i hi => ?_,fun i z hi hz he => ?_,fun z hz => ?_⟩,?_⟩
    · rw [q]; exact exch_lt hb hj (p.1 _ hi)
    · rw [q,q] at he
      have u := congrArg (exch b j) he
      rw [exch_inv,exch_inv] at u
      exact p.2.1 _ _ hi hz u
    · obtain ⟨i,hi,eq⟩ := p.2.2 _ (exch_lt hb hj hz)
      exact ⟨i,hi,by rw [q,eq,exch_inv]⟩
    · intro i z hi hz he
      rw [q]
      rcases ltS.mp hi with rfl|u
      · have eq := hr.1 _ _ _ h he
        exact (show exch b j b = j by simp [exch]).trans eq
      have bne : val M P i ≠ b := fun v => ne_of_lt u (p.2.1 _ _ (trans u hm) hm v)
      have jne : val M P i ≠ j := by
        rw [a i z u hz he]
        rintro rfl
        exact ne_of_lt u (hr.2 _ _ _ he h)
      simpa only [exch,ite_eq_right bne,ite_eq_right jne] using a i z u hz he
  · refine ⟨P,p,fun i j hi hj h => ?_⟩
    rcases ltS.mp hi with rfl|u
    · exact (e ⟨j,hj,h⟩).elim
    · exact a _ _ u hj h

theorem perm_exists (hr : partialBij M R) (n : N M) :
    ∃ P, perm P n ∧ agrees R P n n := by
  apply D.ind (r:=fun i => i ≤ n → ∃ P, perm P n ∧ agrees R P n i) _ _ _ n (refl n)
  · unfold perm agrees edge; fd
  · intro _
    obtain ⟨P,g⟩ := (Computes.ident (o:=bit (zeroTape M))).1
    have e (i) : val M P i = i := g.val_eq i
    refine ⟨P,⟨fun i hi => by rwa [e],fun i j _ _ u => ?_,fun j hj => ⟨j,hj,e j⟩⟩,?_⟩
    · rwa [e,e] at u
    · exact fun i _ hi => (lt0 i hi).elim
  · intro i ih hi
    obtain ⟨P,p,a⟩ := ih (le_of_lt (Sle.mp hi))
    exact perm_insert hr p a (Sle.mp hi)

end IU881.Shift

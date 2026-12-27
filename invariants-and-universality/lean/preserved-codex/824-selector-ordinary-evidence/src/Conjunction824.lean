import Substitution824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.UnionCode
open Indexed
universe u
variable {M : Sets.{u}} (h : ZF M)
def requiresAt (P N : Wire M) (A : O M → Prop) (i : O M) :=
  (∀ j, P i j → A j) ∧ (∀ j, N i j → ¬ A j)

theorem substitute {L : Lists M} {P N : Wire M} (validL : valid L)
    {x y V : M.obj} (s : solves (substLists h L P N) x y V) (i : O M) :
    Holds M V (pair h (two h) i) ↔ requiresAt P N (accepts L x y) i := by
  obtain ⟨U,sub,e⟩ := sectionIn h (zero h) V
  have eq : Holds M U = (fun j => Holds M V (pair h (zero h) j)) :=
    funext fun j => propext (e j)
  have u : solves L x y U := by
    refine ⟨sub,?_⟩
    rw [eq]
    exact source_terms h s
  have obs : ∀ k j, L.out k j → (accepts L x y k ↔ Holds M V (pair h (zero h) j)) := by
    intro k j kj
    constructor
    · rintro ⟨W,w,j',ek,v⟩
      obtain ⟨l,_,un⟩ := validL.2 k
      have jj := (un _ ek).trans (un _ kj).symm
      rw [unique h validL w u,jj] at v
      exact (e _).mp v
    · exact fun a => ⟨U,u,j,kj,(e _).mpr a⟩
  rw [output_term h s,bad_terms h s]
  constructor
  · intro n
    constructor
    · intro k pk
      obtain ⟨j,kj,_⟩ := validL.2 k
      exact (obs k j kj).mpr (Classical.byContradiction fun b => n (.inr ⟨j,⟨k,pk,kj⟩,b⟩))
    · intro k nk ak
      obtain ⟨j,kj,_⟩ := validL.2 k
      exact n (.inl ⟨j,⟨k,nk,kj⟩,(obs _ _ kj).mp ak⟩)
  · rintro ⟨p,n⟩ (⟨j,⟨k,nk,kj⟩,t⟩|⟨j,⟨k,pk,kj⟩,t⟩)
    · exact n k nk ((obs _ _ kj).mpr t)
    · exact t ((obs _ _ kj).mp (p _ pk))

include h in
theorem conjunction {p : M.obj} (hp : code M p) {P N : Wire M}
    (sp : RelIn M P) (sn : RelIn M N) :
    ∃ q, code M q ∧ ∀ x y, real M x → real M y → ∀ i : O M,
      (eval M q x y i.val ↔ requiresAt P N (fun j => eval M p x y j.val) i) := by
  obtain ⟨u,hu,du⟩ := to_plain h hp
  have s := stored_subst h _ _ _ (stored_decode h hu.1.1) sp sn
  have v := subst_wf h _ P N hu.1.2
  obtain ⟨q,hq,r⟩ := compile h s v
  refine ⟨q,hq,?_⟩
  intro x y rx ry i
  obtain ⟨⟨V,sv,un⟩,ev⟩ := r x y rx ry
  have eq : accepts (decode h u) x y = (fun j : O M => eval M p x y j.val) :=
    funext fun j => propext (du _ _ rx ry j)
  rw [← ev,← eq,← substitute h hu.1.2 sv]
  constructor
  · rintro ⟨W,w,j,t,z⟩
    change j = pair h (two h) i at t
    rw [un _ w,t] at z
    exact z
  · exact fun z => ⟨V,sv,_,rfl,z⟩

include h in
theorem reindex {p : M.obj} (hp : code M p) {R : Wire M} (sr : RelIn M R) (f : functional R) :
    ∃ q, code M q ∧ ∀ x y, real M x → real M y → ∀ i j : O M, R i j →
      (eval M q x y i.val ↔ eval M p x y j.val) := by
  have nil : RelIn M (fun _ _ => False) :=
    ⟨M.empty,fun x y => ⟨fun e => h.empty_spec _ e,False.elim⟩⟩
  obtain ⟨q,c,t⟩ := conjunction h hp sr nil
  refine ⟨q,c,?_⟩
  intro x y rx ry i j rij
  obtain ⟨k,_,uniq⟩ := f i
  rw [t _ _ rx ry]
  constructor
  · exact fun e => e.1 _ rij
  · intro e
    exact ⟨fun a ia => by rw [(uniq _ ia).trans (uniq _ rij).symm];exact e,fun _ => False.elim⟩
end Brief824.UnionCode

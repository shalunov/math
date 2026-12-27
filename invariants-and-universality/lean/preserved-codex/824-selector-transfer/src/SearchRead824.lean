import SearchBank824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

variable {D : System M} {p q d U X Y Z x r : M.obj} (s : scheme h D p q d)

def triple (M : Sets.{u}) (p q d x r X Y Z : M.obj) :=
  Circuit.correct M p x r X ∧ Circuit.correct M q r r Y ∧ Circuit.correct M d r r Z

include s
theorem decode_bank (v : sat D U) (a : bank h U X Y Z) :
    ∃ x r, real M x ∧ real M r ∧ triple M p q d x r X Y Z := by
  obtain ⟨f,b,c,e⟩ := (bank_iff h s a).mp v
  obtain ⟨x,rx,t⟩ := extract h X (zero h)
  obtain ⟨r,rr,u⟩ := extract h X (one h)
  have z : ∀ (A : M.obj) l g, copy h U l A →
      (l = one h ∨ l = two h) → (g = zero h ∨ g = one h) → decoded h A g r := by
    intro A l g j k n i
    exact (j.2 _).trans ((f l g i k n).symm.trans ((a.2.1.2 _).symm.trans (u i)))
  exact ⟨x,r,rx,rr,restore h b t u,restore h c
    (z _ _ _ a.2.2.1 (.inl rfl) (.inl rfl)) (z _ _ _ a.2.2.1 (.inl rfl) (.inr rfl)),
    restore h e (z _ _ _ a.2.2.2 (.inr rfl) (.inl rfl)) (z _ _ _ a.2.2.2 (.inr rfl) (.inr rfl))⟩

theorem encode_bank (a : triple M p q d x r X Y Z) : ∃ U, bank h U X Y Z ∧ sat D U := by
  obtain ⟨U,t⟩ := pack h a.1.1 a.2.1.1 a.2.2.1
  refine ⟨U,t,(bank_iff h s t).mpr ⟨?_,release h a.1,release h a.2.1,release h a.2.2⟩⟩
  intro l g i u v
  have e : Holds M U (port h (zero h) (one h) i) ↔ onBit M r i :=
    (t.2.1.2 _).symm.trans (leaves h a.1 i).2
  refine e.trans (Iff.symm ?_)
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · exact (t.2.2.1.2 _).symm.trans (leaves h a.2.1 i).1
  · exact (t.2.2.1.2 _).symm.trans (leaves h a.2.1 i).2
  · exact (t.2.2.2.2 _).symm.trans (leaves h a.2.2 i).1
  · exact (t.2.2.2.2 _).symm.trans (leaves h a.2.2 i).2

/- Every truth table is computed inside the model, with one input
for the complete play and one for the game parameter. -/
omit s in
include h in
theorem compute (cp : code M p) (cq : code M q) (cd : code M d)
    (rx : real M x) (rr : real M r) : ∃ X Y Z, triple M p q d x r X Y Z := by
  obtain ⟨X,a,_⟩ := Circuit.semantics h cp rx rr
  obtain ⟨Y,b,_⟩ := Circuit.semantics h cq rr rr
  obtain ⟨Z,c,_⟩ := Circuit.semantics h cd rr rr
  exact ⟨X,Y,Z,a,b,c⟩
end Brief824.Game

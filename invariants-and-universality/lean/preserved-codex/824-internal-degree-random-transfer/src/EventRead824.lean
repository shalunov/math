import EventLayout824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {A : M.obj}
theorem bank_reads (es : events M A) :
    gives (bank h A) (fun c i => I c.B (c.j.i (M.app A i.val)) c.x c.y) := by
  intro c U e i
  have cp := es.2 i.val i.property
  obtain ⟨E,w,r⟩ := readCode h cp
  obtain ⟨V,v,q⟩ := partition h c U i
  have a : bitGraph A i = Arc M E := funext fun x => funext fun y => propext (r x y)
  have t : reads (expand h E) c V := by
    refine ⟨v,?_⟩
    rw [q]
    intro k
    dsimp only
    rw [e.2]
    simp only [bank,any_comp,any_group,any_copy,a]
    have f (P : O M → Prop) : any (Principal.snd h) P (pair h i k) ↔ P k := by
      simp only [any,Principal.snd_eq,exists_eq_left]
    rw [f,f]
    rfl
  have m := graph_reads h cp r c V t (zero h)
  rw [q] at m
  change (∃ k, k = root h ∧ valAt c U (pair h i k)) ↔
    eval c.B (c.j.i (M.app A i.val)) c.x c.y (c.j.i M.empty) at m
  change (∃ k, k = pair h i (root h) ∧ valAt c U k) ↔ _
  simp only [exists_eq_left,c.j.empty] at m ⊢
  exact m

include h in
theorem event_family (es : events M A) :
    coded (fun (c : Context M) i => I c.B (c.j.i (M.app A i.val)) c.x c.y) :=
  ⟨_,bank_stored h es,bank_valid h es,bank_reads h es⟩

def reads_bits (M : Sets.{u}) (A p : M.obj) :=
  ∀ {B : Sets.{u}} (j : Inner M B) {x y : B.obj}, real B x → real B y →
    ∀ n, nat B n → (eval B (j.i p) x y n ↔ I B (B.app (j.i A) n) x y)

include h in
theorem event_reading (es : events M A) : ∃ p, code M p ∧ reads_bits M A p := by
  obtain ⟨p,cp,e⟩ := export_code h (event_family h es)
  obtain ⟨D,t⟩ := es.1
  refine ⟨p,cp,?_⟩
  intro B j x y rx ry n nn
  obtain ⟨k,nk,rfl⟩ := j.nat_back nn
  rw [j.app t nk]
  exact e ⟨B,j,x,y,rx,ry⟩ ⟨k,nk⟩

theorem read_bits {B : Sets.{u}} (j : Inner M B) {p : M.obj} (e : reads_bits M A p)
    {f : B.obj} (t : represented B (j.i p) f) {r : B.obj} (rr : real B r) {k : B.obj} (nk : nat B k) :
    B.app (B.app f r) k = B.one ↔ I B (B.app (j.i A) k) r r :=
  (t.2.2 _ _ rr nk).trans (e j rr rr _ nk)

theorem inner_reader (es : events M A) :
    ∃ p f, code M p ∧ reads_bits M A p ∧ represented M p f ∧ Word.allBasic h f ∧
      ∀ r k, real M r → nat M k → (M.app (M.app f r) k = M.one ↔ I M (M.app A k) r r) := by
  obtain ⟨p,t,e⟩ := event_reading h es
  obtain ⟨f,m⟩ := h.read_function t
  refine ⟨p,f,t,e,m,(Word.allBasic_iff h f).mpr ((codedMap_iff _).mpr ⟨p,m⟩),?_⟩
  exact fun _ _ rr nk => read_bits (same h) e m rr nk
end Brief824.Degree

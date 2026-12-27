import NodeChildren824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {C Q V S T p f W E d q : M.obj}


open Syntax UnionCode Run
variable {N : Sets.{u}} (j : Inner M N) {A : M.obj}
def membershipF : Formula := someQ (both (cell 2 1 0) (.mem 0 3))

theorem membership_ok (a : events M A) (H : N.obj) {i : M.obj} (ni : nat M i) :
    membershipF.holds N.mem (push (j.i i) (push (j.i A) fun _ => H)) ↔
      N.mem (j.i (M.app A i)) H := by
  obtain ⟨_,t⟩ := a.1
  have b := (j.map_iff ..).mpr t
  have n := (j.mem i M.omega).mpr ni
  simp only [membershipF,some_ok,both_ok,cell_ok _ j.outside,mem_ok,push,
    j.outside.cell_app b n,exists_eq_left',j.app t ni]

theorem set_of_events (a : events M A) (H : N.obj) :
    ∃ U, N.sub U N.omega ∧ ∀ i, nat M i →
      (N.mem (j.i i) U ↔ N.mem (j.i (M.app A i)) H) := by
  obtain ⟨U,t⟩ := j.outside.separation membershipF (push (j.i A) fun _ => H) N.omega
  refine ⟨U,fun x u => ((t x).mp u).1,fun i ni => ?_⟩
  rw [t,and_iff_right (show N.mem (j.i i) N.omega from (j.nat_iff i).mpr ni),membership_ok j a H ni]

def randomPoint (H r : N.obj) :=
  real N r ∧ ∀ i, nat M i → ∀ q, code M q →
    (∀ x, real M x → (event M q x ↔ M.app x i = M.one)) →
    (N.app r (j.i i) = N.one ↔ N.mem (j.i q) H)

theorem bit_events (d : ∀ D, ∃ E, wellOrder M D E) (h : ZF M) :
    ∃ U, events M U ∧ ∀ i, nat M i → ∀ x, real M x →
      (event M (M.app U i) x ↔ M.app x i = M.one) := by
  obtain ⟨p,b,e⟩ := export_code h (left_code h)
  obtain ⟨U,t,v⟩ := separate_outputs h d b
  exact ⟨U,t,fun i ni x rx =>
    (v i ni x rx).trans (e ⟨M,same h,x,x,rx,rx⟩ ⟨i,ni⟩)⟩

include h in
theorem event_at_node {x U i : M.obj} (cp : code M p) (rx : real M x)
    (b : Circuit.correct M p x x U) (v : idx M M.two M.empty i) :
    event M p x ↔ M.mem i U := by
  obtain ⟨_,_,l⟩ := Circuit.semantics h cp rx rx
  constructor
  · rintro ⟨W,k,a,t,m,w⟩
    have e := (l W ⟨a,w⟩).trans (l U b).symm
    rw [e,Address.index_unique h t v] at m
    exact m
  · exact fun m => ⟨U,i,b.1,v,m,b.2⟩

theorem identity_reader (h : ZF M) :
    ∃ f, codedMap M f ∧ ∀ x, real M x → M.app f x = x := by
  obtain ⟨p,b,e⟩ := export_code h (left_code h)
  obtain ⟨f,m⟩ := h.read_function b
  refine ⟨f,(codedMap_iff _).mpr ⟨p,m⟩,fun x rx => h.bit_ext (ZF.real_image m rx) rx ?_⟩
  intro i ni
  exact (m.2.2 _ _ rx ni).trans (e ⟨M,same h,x,x,rx,rx⟩ ⟨i,ni⟩)

end Brief824.Degree

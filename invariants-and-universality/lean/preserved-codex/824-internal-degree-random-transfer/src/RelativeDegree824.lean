import CandidateNames824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {N : Sets.{u}} (j : Inner M N) {p q : M.obj}
def acrossCones (p : M.obj) :=
  ∀ b r, real M b → real M r → ∀ d sign,
    degreeSearch j b p r d sign ∧
    (above N (j.i b) (j.i p) (j.i r) d sign ↔ above M b p r d sign)

theorem across_ranks (cq : code M q) (a : absoluteness M p q) :
    acrossCones j p :=
  fun _ _ rb rr d s => ⟨ranked j cq a rb rr d s,readback j (ranked j cq a rb rr d (!s))⟩

theorem payoff_plain (cq : code M q) (a : absoluteness M p q) :
    ∃ u, Borel j.outside u ∧ ∀ x r, real N x → real N r →
      (Ordinary.test j.outside u x r ↔ ∀ y, real N y →
        Abacus.computes N x y → Abacus.computes N y x → I N (j.i p) y r) := by
  obtain ⟨u,t,e⟩ := to_plain j.outside ((j.code_iff _).mpr cq)
  refine ⟨u,t,?_⟩
  intro x r rx rr
  refine (e x r rx rr (zero j.outside)).trans ((a j rx rr).trans ?_)
  constructor
  · exact fun b y ry k l => b y ry ⟨(Abacus.computes_iff j.outside ry).mp k,
      (Abacus.computes_iff j.outside rx).mp l⟩
  · exact fun b y ry k => b y ry ((Abacus.computes_iff j.outside ry).mpr k.1)
      ((Abacus.computes_iff j.outside rx).mpr k.2)

theorem intersect_downward (a : absoluteness M p q)
    (u : ∀ y, real N y → ideal N (j.i p) y) :
    ∀ x r s, real N x → real N r → real N s → tle N r s →
      I N (j.i q) x s → I N (j.i q) x r := by
  intro x r s rx rr rs w e
  exact (a j rx rr).mpr fun y ry k => (u y ry).2.1 _ _ rr rs w ((a j rx rs).mp e _ ry k)

def insideStep (p q : M.obj) :=
  code M q ∧ absoluteness M p q ∧ acrossCones j p ∧
  (∃ u, Borel j.outside u ∧ ∀ x r, real N x → real N r →
    (Ordinary.test j.outside u x r ↔ ∀ y, real N y →
      Abacus.computes N x y → Abacus.computes N y x → I N (j.i p) y r)) ∧
  ∃ C Q V R G, classes M C Q V ∧
    (∀ X Y, M.atPair G X Y ↔ M.mem X Q ∧ M.mem Y Q ∧ belowClass M X Y) ∧
    randomCalculus j.inside Q V R ∧ candidates j Q V R q

theorem inner_step (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L) (cp : code M p) :
    ∃ q, insideStep j p q := by
  obtain ⟨q,c,a⟩ := intersection j.inside cp
  obtain ⟨C,Q,V,t⟩ := class_graph j.inside
  obtain ⟨G,e⟩ := class_order j.inside t
  obtain ⟨R,b⟩ := random_name j.inside z wo t
  exact ⟨q,c,a,across_ranks j c a,payoff_plain j c a,C,Q,V,R,G,t,e,calculus j.inside z wo t b,
    candidate_names j z wo t b c⟩

def relativeStep (M : Sets.{u}) (p : M.obj) :=
  ∃ (D : Sets.{u}) (e : Inner D M) (a q : D.obj),
    pureZFC D ∧ code D a ∧ e.i a = p ∧
    (∀ x, (∃ y, e.i y = x) ↔ inside M p x) ∧ (∀ y, inside D a y) ∧
    sharesOrdinals e ∧ e.i D.omega = M.omega ∧ insideStep e a q ∧
    ((∀ y, real M y → ideal M p y) →
      (∀ y, real D y → ideal D a y) ∧
      (∀ x r s, real D x → real D r → real D s → tle D r s → I D q x s → I D q x r) ∧
      (∀ x r s, real M x → real M r → real M s → tle M r s → I M (e.i q) x s → I M (e.i q) x r)) ∧
    (cone D (fun x => I D a x x) → cone M (fun x => I M p x x))

include h in
theorem relative_payoff (cp : code M p) : relativeStep M p := by
  obtain ⟨D,e,a,z,ca,w,b,k,u,v,_,_,l,_,_,i,_,r,_⟩ := real_code_inner_model h cp
  have wo (X) : ∃ L, wellOrder D X L := by
    obtain ⟨L,m,_⟩ := l X
    exact ⟨L,m⟩
  obtain ⟨q,t⟩ := inner_step e z.2 wo ca
  refine ⟨D,e,a,q,z,ca,w,b,k,u,v,t,?_,r⟩
  intro g
  exact ⟨i g,intersect_downward (Degree.same e.inside) t.2.1 (i g),
    intersect_downward e t.2.1 (w.symm ▸ g)⟩
end Brief824.Degree

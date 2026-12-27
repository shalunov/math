import CoinWords824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
def job (M : Sets.{u}) (J s u v : M.obj) := M.atPair J (M.ordered s u) v
/-- For a set D of n-bit prefixes, pack its product with the k-bit words
into the n-bit words. This is the finite inequality |D|/2^n ≤ 2^(-k).
Multiple witnesses are permitted but no slot may serve two requests. -/
def packs (M : Sets.{u}) (k n D J : M.obj) :=
  (∀ s, M.mem s D → ∀ u, M.Map u k M.two →
    ∃ v, M.Map v n M.two ∧ job M J s u v) ∧
  ∀ s t u w v, M.mem s D → M.mem t D → M.Map u k M.two → M.Map w k M.two →
    M.Map v n M.two → job M J s u v → job M J t w v → s = t ∧ u = w

def tagIn (M : Sets.{u}) (f s b t : M.obj) :=
  (b = M.empty ∧ s = t) ∨ (b = M.one ∧ M.atPair f s t)
def booked (M : Sets.{u}) (B J f s u v : M.obj) :=
  ∃ t b w, M.mem t B ∧ tagIn M f s b t ∧ cons M M.two u b w ∧ job M J t w v
def jobF (J s u v : Nat) :=
  someQ (both (ord 0 (s+1) (u+1)) (cell (J+1) 0 (v+1)))
def bookF (B J f s u v a z o d : Nat) :=
  someQ (someQ (someQ (both (.mem 2 (B+3))
    (both (either (both (.eq 1 (z+3)) (.eq (s+3) 2))
      (both (.eq 1 (o+3)) (cell (f+3) (s+3) 2)))
      (both (Relative.F.consF (a+3) (z+3) (d+3) (u+3) 1 0)
        (jobF (J+3) 2 0 (v+3)))))))
include h

theorem job_ok (v : Nat → M.obj) (J s u i : Nat) :
    (jobF J s u i).holds M.mem v ↔ job M (v J) (v s) (v u) (v i) := by
  simp only [jobF,both_ok,some_ok,ord_ok _ h,cell_ok _ h,push,exists_eq_left,job]

theorem book_ok (r : Nat → M.obj) (B J f s u v a z o d : Nat)
    (na : r a = M.omega) (ez : r z = M.empty) (eo : r o = M.one) (ed : r d = M.two) :
    (bookF B J f s u v a z o d).holds M.mem r ↔ booked M (r B) (r J) (r f) (r s) (r u) (r v) := by
  have c := fun t b w => Relative.F.cons_ok h (push w (push b (push t r)))
    (a+3) (z+3) (d+3) (u+3) 1 0 na ez
  simp only [bookF,some_ok,both_ok,mem_ok,eq_ok,either_ok,cell_ok _ h,c,job_ok h,push,
    ez,eo,ed,booked,tagIn]

theorem booking (B J f D : M.obj) :
    ∃ K, ∀ s u v, M.mem s D → env M M.two u → env M M.two v →
      (job M K s u v ↔ booked M B J f s u v) := by
  let q := someQ (someQ (someQ (someQ (both (ord 4 0 1) (both (ord 0 3 2)
    (bookF 5 6 7 3 2 1 8 9 10 11))))))
  let r := push B (push J (push f (push M.omega (push M.empty (push M.one fun _ => M.two)))))
  obtain ⟨H,e⟩ := Game.finite_domain h
  obtain ⟨K,t⟩ := h.separation q r (prodBound M (prodBound M D H) H)
  refine ⟨K,?_⟩
  intro s u v m a b
  have inH (x) (c : env M M.two x) : M.mem x H := by
    obtain ⟨n,nm,g⟩ := c
    exact (e x).mpr ⟨⟨n,nm⟩,g⟩
  have i := bounded_pair h (bounded_pair h m (inH u a)) (inH v b)
  rw [job,Sets.atPair,t,and_iff_right i]
  have c := fun l p y x => book_ok h
    (push x (push y (push p (push l (push (M.ordered (M.ordered s u) v) r)))))
    5 6 7 3 2 1 8 9 10 11 rfl rfl rfl rfl
  simp only [q,some_ok,both_ok,ord_ok _ h,c,push,r]
  constructor
  · rintro ⟨l,p,y,_,z,rfl,k⟩
    obtain ⟨a',rfl⟩ := h.ordered_inj z
    obtain ⟨rfl,rfl⟩ := h.ordered_inj a'
    exact k
  · exact fun k => ⟨s,u,v,_,rfl,rfl,k⟩
end Brief824.Degree

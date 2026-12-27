import CoinTail824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {F K n k D : M.obj}
include h
theorem segment {l n : M.obj} (nn : nat M n) (t : M.mem l (M.succ n)) : M.sub l n := by
  rcases (h.succ_iff ..).mp t with rfl|m
  · exact fun _ => id
  · exact (ZF.downward h.omega_ord nn).1 _ m

theorem combined_open (z : choice M) (m : M.Map F M.omega D) (e : budget M k K)
    (s : ∀ i, nat M i → smallOpen M (M.app F i) (M.app K (M.succ i))) :
    ∃ V, smallOpen M V k ∧ ∀ x, real M x → ∀ i, nat M i → openCover M (M.app F i) x → openCover M V x := by
  obtain ⟨H,t⟩ := Game.finite_domain h
  let f := someQ (someQ (both (.mem 0 3) (both (.mem 1 0)
    (someQ (both (cell 5 2 0) (atLevelF 4 6 0 1 3))))))
  let v := push M.omega (push F fun _ => M.two)
  obtain ⟨V,b⟩ := h.separation f v H
  have q (x) : M.mem x V ↔ ∃ i j, nat M j ∧ M.mem i j ∧ covered M (M.app F i) j x := by
    rw [b]
    simp only [f,some_ok,both_ok,mem_ok,cell_ok _ h,push,v]
    have l := fun i j (nj : nat M j) U => level_ok h (push U (push j (push i (push x v)))) 4 6 0 1 3 rfl rfl nj
    constructor
    · rintro ⟨_,i,j,nj,a,U,u,r⟩
      rw [← (h.fmap m u).2] at r
      exact ⟨i,j,nj,a,(l i j nj _).mp r⟩
    · rintro ⟨i,j,nj,a,r⟩
      exact ⟨(t _).mpr ⟨⟨j,nj⟩,r.1⟩,i,j,nj,a,_,(m.2 i (h.lt_nat nj a)).2,(l i j nj _).mpr r⟩
  refine ⟨V,?_,?_⟩
  · intro n nn
    obtain ⟨A,g,p⟩ := tail_zero h z m e s nn
    rw [e.2.1] at p
    refine ⟨A,?_,p⟩
    rintro x ⟨mx,y,l,r,u,nl,my,a⟩
    obtain ⟨i,j,nj,ij,my',c,d,t',w,nd,mc,v'⟩ := (q _).mp r
    have eq := Game.length_unique h (n := ⟨_,nl⟩) (m := ⟨_,nj⟩) my my'
    have le : l = j := congrArg Subtype.val eq
    subst j
    have il := segment h nn u _ ij
    apply g
    have jn := (h.succ_iff ..).mpr (Or.inr il)
    have dn := (ZF.downward h.omega_ord (h.succ_nat nn)).1 _ u
    have le' : M.mem d (M.succ n) := by
      rcases (h.succ_iff ..).mp w with rfl|z'
      · exact u
      · exact dn _ z'
    exact ⟨i,jn,h.zero_le (h.lt_nat nn il),mx,c,d,t',le',nd,mc,
      fun j t'' => (a j (segment h nl w _ t'')).trans (v' j t'')⟩
  · rintro x rx i ni ⟨y,l,r,nl,my,a⟩
    obtain ⟨j,nj,b',u⟩ := enlarge h ni nl
    obtain ⟨s',ms,v'⟩ := Game.initial h rx ⟨j,nj⟩
    have t' := (h.succ_iff ..).mpr (Or.inr u)
    exact ⟨s',j,(q _).mpr ⟨i,j,nj,b',ms,y,l,r,t',nl,my,
      fun d g => (v' d (segment h nj t' _ g)).symm.trans (a _ g)⟩,nj,ms,v'⟩

theorem sigma_bound (z : choice M) (d : ∀ D, ∃ E, wellOrder M D E)
    {A q : M.obj} (a : events M A) (cq : code M q)
    (s : ∀ i, nat M i → aeLe M (event M (M.app A i)) (event M q)) :
    aeLe M (fun x => ∃ i, nat M i ∧ event M (M.app A i) x) (event M q) := by
  intro k nk
  obtain ⟨K,e⟩ := budget_exists h nk
  obtain ⟨G,Y,m,o⟩ := cover_table h a cq e s d
  obtain ⟨V,u,v⟩ := combined_open h z m e (fun i ni => (o i ni).1)
  refine ⟨V,u,?_⟩
  rintro x rx ⟨⟨i,ni,t⟩,b⟩
  exact v _ rx _ ni ((o _ ni).2 x rx ⟨t,b⟩)
end Brief824.Degree

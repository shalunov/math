import TransPlan824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

open Classical
def live (M : Sets.{u}) (G i v : M.obj) := regVec M v ∧ M.atPair G i v
def closedRun (p : Program M) (y G : M.obj) :=
  ∀ i v j w, live M G i v → M.mem i p.len → nat M j → regVec M w →
    step M y p.op p.reg p.yes p.no i v j w → live M G j w

def liveF (w G i v : Nat) := both (mapGraph v w w) (cell G i v)
variable {r : Program M} {G x y n i v j w : M.obj}
include h

theorem live_ok (s : Nat → M.obj) (a b c d : Nat) (e : s a = M.omega) :
    (liveF a b c d).holds M.mem s ↔ live M (s b) (s c) (s d) := by
  rw [liveF,both_ok,mapGraph_ok h,cell_ok _ h,e]
  rfl

theorem run_domain (u : program r) (ry : real M y) (nn : nat M n) :
    ∃ G, closedRun r y G ∧
      (∃ v, live M G M.empty v ∧ M.app v M.empty = n ∧
        ∀ k, nat M k → k ≠ M.empty → M.app v k = M.empty) ∧
      ∀ j v, live M G j v → ¬ M.mem j r.len → M.app v M.empty = M.app x n → run r x y n := by
  let p := someQ (someQ (both (ord 2 1 0) flightF))
  let s := push y (push y (push y (push y (push y (flightCtx r y n)))))
  obtain ⟨H,e⟩ := h.separation p s (prodBound M M.omega (vectors M))
  have d (i v) : live M H i v ↔ nat M i ∧ regVec M v ∧ flight r y n i v := by
    unfold live Sets.atPair
    rw [e]
    have t : ∀ i' v', flightF.holds M.mem (push v' (push i' (push (M.ordered i v) s))) ↔
        flight r y n i' v' := fun _ _ => flight_ok h u ry n _ _ _ _ _ _ _ _
    simp only [p,some_ok,both_ok,ord_ok _ h,push,t]
    constructor
    · rintro ⟨m,_,_,_,eq,a⟩
      obtain ⟨rfl,rfl⟩ := h.ordered_inj eq
      obtain ⟨k,P,R,nk,mp,mr,l,z,c,eq',eq''⟩ := a
      have ni := (mp.2 _ ((h.succ_iff k k).mpr (.inl rfl))).1
      rw [eq'] at ni
      exact ⟨ni,m,k,P,R,nk,mp,mr,l,z,c,eq',eq''⟩
    exact fun ⟨ni,m,a⟩ => ⟨m,bounded_pair h ni (vectors_mem h m),i,v,rfl,a⟩
  refine ⟨H,fun _ _ _ _ a l b m t => (d ..).mpr ⟨b,m,
    flight_more h ((d ..).mp a).2.2 l b m t⟩,?_,?_⟩
  · obtain ⟨v,a,m,k,t,z⟩ := flight_start h r y nn
    refine ⟨v,(d ..).mpr ⟨h.zero_nat,m,a⟩,k,fun i ni ne => ?_⟩
    by_cases b : i = M.one
    · rwa [b]
    exact z i ni ne b
  intro j v m l t
  obtain ⟨_,_,k,P,R,nk,mp,mr,a,⟨b,c,d'⟩,g,rfl,rfl⟩ := (d _ _).mp m
  exact ⟨k,P,R,_,nk,mp,mr,a,b,c,d',g,l,t⟩

variable {a b c d : M.obj}
def fixedAway (M : Sets.{u}) (v w a b c : M.obj) :=
  ∀ i, nat M i → i ≠ a → i ≠ b → i ≠ c → M.app w i = M.app v i

omit h in
theorem dec_zero (u : closedRun r y G) (l : line r i ⟨M.one,a,j,b⟩)
    (nj : nat M j) (v' : live M G i v) (z : M.app v a = M.empty) : live M G j v := by
  obtain ⟨m,op,rg,yes,_⟩ := l
  refine u _ _ _ _ v' m nj v'.1 ⟨fun _ _ _ => rfl,
    .inr (.inl ⟨op,.inl ⟨?_,yes.symm,rfl⟩⟩)⟩
  rw [rg]
  exact z

theorem dec_pos (u : closedRun r y G) (l : line r i ⟨M.one,a,b,j⟩)
    (nj : nat M j) (na : nat M a) (v' : live M G i v) (nc : nat M c)
    (z : M.app v a = M.succ c) :
    ∃ w, live M G j w ∧ M.app w a = c ∧ ∀ k, nat M k → k ≠ a → M.app w k = M.app v k := by
  obtain ⟨m,op,rg,_,no⟩ := l
  obtain ⟨w,mw,f,t⟩ := change_reg h v'.1 na nc
  refine ⟨w,u _ _ _ _ v' m nj mw ⟨?_,.inr (.inl ⟨op,.inr ⟨?_,no.symm⟩⟩)⟩,t,f⟩
  · rw [rg]
    exact f
  rw [rg]
  exact z.trans (congrArg _ t.symm)

theorem inc_cell (u : closedRun r y G) (l : line r i ⟨M.empty,a,j,b⟩)
    (nj : nat M j) (na : nat M a) (v' : live M G i v) :
    ∃ w, live M G j w ∧ M.app w a = M.succ (M.app v a) ∧
      ∀ k, nat M k → k ≠ a → M.app w k = M.app v k := by
  obtain ⟨m,op,rg,yes,_⟩ := l
  obtain ⟨w,mw,f,t⟩ := change_reg h v'.1 na (h.succ_nat (v'.1.2 _ na).1)
  refine ⟨w,u _ _ _ _ v' m nj mw ⟨?_,.inl ⟨op,yes.symm,?_⟩⟩,t,f⟩
  · rw [rg]
    exact f
  rw [rg]
  exact t
end Brief824.Degree

import AlgReach824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {n y D J : M.obj} {q : Program M}

def loopClosed (M : Sets.{u}) (J G : M.obj) :=
  ∀ i j, nat M i → nat M j → M.atPair G (M.succ i) j → M.atPair G i (M.app J j)

def orbit (M : Sets.{u}) (D J : M.obj) :=
  regVec M D ∧ M.app D M.empty = M.empty ∧
    ∀ n, nat M n → M.app D (M.succ n) = M.app J (M.app D n)

def loopF (w J G : Nat) := Formula.all (.all (.imp (.mem 1 (w+2)) (.imp (.mem 0 (w+2))
  (Run.F.inc 1 (.imp (cell (G+3) 0 1) (Run.F.fetch (J+3) 1 (cell (G+4) 3 0)))))))

include h
theorem loop_ok (s : Nat → M.obj) (w j g : Nat) (a : s w = M.omega) (m : regVec M (s j)) :
    (loopF w j g).holds M.mem s ↔ loopClosed M (s j) (s g) := by
  simp only [loopF,all_ok,imp_ok,mem_ok,Run.F.inc_ok h _,cell_ok _ h,push,a,loopClosed,nat]
  refine forall_congr' fun i => forall_congr' fun k =>
    imp_congr_right fun _ => imp_congr_right fun t => imp_congr_right fun _ => ?_
  simp only [Run.F.fetch,some_ok,both_ok,cell_ok _ h,push,h.cell_app m t,Run.F.exists_at]

theorem complete_loop (m : regVec M J) (o : orbit M D J) :
    ∀ i, nat M i → ∀ G, loopClosed M J G → M.atPair G i M.empty → M.atPair G M.empty (M.app D i) := by
  let F := Formula.all (.imp (loopF 2 3 0)
    (.imp (cell 0 1 4) (Run.F.fetch 5 1 (cell 1 5 0))))
  let s := push M.omega (push J (push M.empty fun _ => D))
  refine inductionNat h _ F s ?_ ?_ ?_
  · intro i ni
    unfold F
    rw [all_ok]
    apply forall_congr'
    intro G
    rw [imp_ok,loop_ok h _ 2 3 0 rfl m,imp_ok,cell_ok _ h,Run.F.fetch_ok h (push G (push i s)) 5 1 _ o.1 ni,cell_ok _ h]
    rfl
  · intro G _ e
    rwa [o.2.1]
  intro i ni ih G c e
  obtain ⟨U,u⟩ := rel_by h (fun i j => M.atPair G i.val (M.app J j.val))
    (Run.F.fetch 3 0 (cell 5 2 0)) (push J fun _ => G)
    (by
      intro a b k
      simp only [Run.F.fetch,some_ok,both_ok,cell_ok _ h,push,h.cell_app m b.property,Run.F.exists_at])
  have v (a b) (na : nat M a) (nb : nat M b) :
      M.atPair U a b ↔ M.atPair G a (M.app J b) := u ⟨a,na⟩ ⟨b,nb⟩
  have t : loopClosed M J U := by
    intro a b na nb r
    exact (v _ _ na (m.2 _ nb).1).mpr (c _ _ na (m.2 _ nb).1 ((v _ _ (h.succ_nat na) nb).mp r))
  rw [o.2.2 _ ni]
  exact (v _ _ h.zero_nat (o.1.2 i ni).1).mp (ih U t ((v _ _ ni h.zero_nat).mpr
    (c _ _ ni h.zero_nat e)))

theorem consume (pr : program q) (ry : real M y) (m : regVec M J) (o : orbit M D J)
    (nn : nat M n)
    (t : ∀ a b, nat M a → nat M b → reached q y n M.empty (M.succ a) b →
      reached q y n M.empty a (M.app J b)) :
    reached q y n M.empty M.empty (M.app D n) := by
  obtain ⟨G,w⟩ := arrived_internal h pr ry n M.empty
  have e (a b) (na : nat M a) (nb : nat M b) :
      M.atPair G a b ↔ reached q y n M.empty a b := w ⟨a,na⟩ ⟨b,nb⟩
  refine (e _ _ h.zero_nat (o.1.2 _ nn).1).mp (complete_loop h m o n nn G ?_
    ((e _ _ nn h.zero_nat).mpr (flight_start h q y nn)))
  exact fun a b na nb u => (e _ _ na (m.2 _ nb).1).mpr
    (t a b na nb ((e _ _ (h.succ_nat na) nb).mp u))

theorem orbit_exists (m : regVec M J) : ∃ D, orbit M D J := by
  have e (x) (nx : nat M x) : Path.least M M.omega J x (M.app J x) := by
    refine ⟨(m.2 x nx).1,(m.2 x nx).2,?_⟩
    rintro t lt ⟨_,b⟩
    exact h.no_loop _ ((h.fmap m b).2.symm ▸ lt)
  obtain ⟨D,c,d,r⟩ := Path.closure h (E := J) (S := M.omega) (fun _ => id) h.zero_nat
  have z : ∀ y, M.atPair D M.empty y → y = M.empty := by
    intro y a
    apply Classical.byContradiction
    intro ne
    obtain ⟨i,_,_,_,_,u⟩ := Path.every_step h c (d _ _ a).2.2 (fun eq => ne eq.2)
    exact h.empty_spec _ (u ▸ (h.succ_iff ..).mpr (.inl rfl))
  have mg : regVec M D := by
    apply (h.map_via_cells ..).mpr
    refine ⟨?_,?_⟩
    · intro t mt
      obtain ⟨a,b,rfl⟩ := r _ mt
      exact ⟨a,b,(d _ _ mt).1,(d _ _ mt).2.1,rfl⟩
    refine h.omega_induction _ (someQ (both (cell 2 1 0) (.all (.imp (cell 3 2 0) (.eq 0 1)))))
      (fun _ => D) ?_ ⟨_,c.1,z⟩ ?_
    · intro _
      simp only [some_ok,both_ok,cell_ok _ h,all_ok,imp_ok,eq_ok,push]
    rintro i ni ⟨x,l,u⟩
    refine ⟨_,c.2 _ _ _ ni l (e _ (d _ _ l).2.1),?_⟩
    intro y t
    obtain ⟨j,b,nj,g,f,w⟩ := Path.every_step h c (d _ _ t).2.2
      (fun eq => h.empty_spec i (eq.1 ▸ (h.succ_iff ..).mpr (.inl rfl)))
    obtain rfl := Path.succ_inj h nj ni w
    obtain rfl := u b g
    exact (h.fmap m f.2.1).2.symm
  exact ⟨D,mg,z _ (mg.2 _ h.zero_nat).2,fun _ t =>
    (h.fmap mg (c.2 _ _ _ t (mg.2 _ t).2 (e _ (mg.2 _ t).1))).2⟩
end Brief824.Degree

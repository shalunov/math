import AlgFork824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {n y D A B : M.obj} {q : Program M}
def indexBit (M : Sets.{u}) (odd : Bool) (D i : M.obj) :=
  if odd then M.succ (M.app D i) else M.app D i
include h

theorem transfer_counter (P : M.obj → M.obj → Prop)
    (v : RelIn M (fun a b => P a.val b.val)) (nn : nat M n)
    (u : ∀ i j, nat M i → nat M j → P (M.succ i) j → P i (M.succ j))
    (e : P n M.empty) : P M.empty n := by
  obtain ⟨G,g⟩ := v
  obtain ⟨J,m,t⟩ := affine_step h false
  obtain ⟨I,k,s⟩ := h.tabulate (D := M.omega) (Y := M.omega) (fun i j => j = i) (.eq 0 2)
    (fun _ => M.empty) (fun _ _ _ _ => Iff.rfl) (fun _ ni => ⟨_,ni,rfl,fun _ x => x⟩)
  have v' (i j) (ni : nat M i) (nj : nat M j) : M.atPair G i j ↔ P i j := g ⟨i,ni⟩ ⟨j,nj⟩
  have o : orbit M I J := by
    refine ⟨k,s _ h.zero_nat,fun i ni => ?_⟩
    rw [s _ (h.succ_nat ni),s i ni,t i ni]
    rfl
  refine (v' _ _ h.zero_nat nn).mp ?_
  have a := complete_loop h m o n nn G
  rw [s _ nn] at a
  refine a ?_ ((v' _ _ nn h.zero_nat).mpr e)
  intro i j ni nj b
  rw [t _ nj]
  exact (v' _ _ ni (h.succ_nat nj)).mpr (u _ _ ni nj ((v' _ _ (h.succ_nat ni) nj).mp b))

theorem halves (pr : program q) (ry : real M y) (w : fork q A B) (d : affine M true D)
    (odd : Bool) (nn : nat M n) :
    reached q y (indexBit M odd D n) M.empty (if odd then M.one else M.empty) n := by
  let z := indexBit M odd D n
  let P := fun i j => reached q y z M.empty (indexBit M odd D i) j
  have natBit (a) (na : nat M a) : nat M (indexBit M odd D a) := by
    have t := (d.1.2 _ na).1
    unfold indexBit
    split
    · exact h.succ_nat t
    exact t
  have v : RelIn M (fun a b => P a.val b.val) := by
    obtain ⟨G,u⟩ := arrived_internal h pr ry z M.empty
    have f (i j) (ni : nat M i) (nj : nat M j) :
        M.atPair G (indexBit M odd D i) j ↔ P i j :=
      u ⟨_,natBit i ni⟩ ⟨j,nj⟩
    cases odd
    · refine rel_by h _ (Run.F.fetch 3 1 (cell 5 0 1)) (push D fun _ => G) ?_
      intro i j _
      simp only [Run.F.fetch,some_ok,both_ok,cell_ok _ h,push,h.cell_app d.1 i.property,Run.F.exists_at]
      exact f _ _ i.property j.property
    · refine rel_by h _ (Run.F.fetch 3 1 (Run.F.inc 0 (cell 6 0 2))) (push D fun _ => G) ?_
      intro i j _
      simp only [Run.F.fetch,some_ok,both_ok,Run.F.inc_ok h _,cell_ok _ h,push,
        h.cell_app d.1 i.property,Run.F.exists_at]
      exact f _ _ i.property j.property
  have e : P n M.empty := flight_start h q y (natBit n nn)
  have p : P M.empty n := by
    refine transfer_counter h P v nn ?_ e
    intro i j ni _ r
    have t : indexBit M odd D (M.succ i) = M.succ (M.succ (indexBit M odd D i)) := by
      unfold indexBit
      rw [d.2.2 i ni]
      cases odd <;> rfl
    unfold P at *
    rw [t] at r
    exact read_inc h w.2.2.1 (read_take h w.2.1 (natBit _ ni)
      (read_take h w.1 (h.succ_nat (natBit _ ni)) r))
  unfold P at p
  have t : indexBit M odd D M.empty = if odd then M.one else M.empty := by
    rw [indexBit,d.2.1]
    rfl
  rwa [t] at p

theorem reload {k l : Nat} {dest x : M.obj}
    (pr : program q) (ry : real M y) (s : branchLine q k l dest)
    (v : machineLine q l 0 0 k 0) (nd : nat M dest) (nn : nat M n)
    (u : reached q y x (number M k) M.empty n) :
    reached q y x dest n M.empty := by
  let P := fun i j => reached q y x (number M k) j i
  obtain ⟨G,r⟩ := arrived_internal h pr ry x (number M k)
  have a : RelIn M (fun i j => P i.val j.val) :=
    rel_by h _ (cell 3 0 1) (fun _ => G) fun i j _ => (cell_ok _ h ..).trans (r j i)
  have o : nat M M.one := h.succ_nat h.zero_nat
  have f : P M.empty n := by
    refine transfer_counter h P a nn ?_ u
    rintro i j ni nj ⟨W,p,m,t,b,w⟩
    obtain ⟨U,mu,g,e⟩ := change_reg h m o ni
    have y' : flight q y x (number M l) U := by
      refine flight_more h p s.1 (number_nat h l) mu
        ⟨?_,.inr (.inl ⟨s.2.1,.inr ⟨?_,s.2.2.2.2.symm⟩⟩)⟩
      · rw [s.2.2.1]
        exact g
      · rw [s.2.2.1,e,b]
    obtain ⟨T,mt,c,d⟩ := change_reg h mu h.zero_nat (h.succ_nat nj)
    refine ⟨T,flight_more h y' v.1 (number_nat h k) mt ?_,mt,d,
      (c _ o h.zero_ne_one.symm).trans e,fun i' ni' z' o' =>
        (c _ ni' z').trans ((g _ ni' o').trans (w i' ni' z' o'))⟩
    refine ⟨?_,.inl ⟨v.2.1,v.2.2.2.1.symm,?_⟩⟩
    · rw [v.2.2.1]
      exact c
    rw [v.2.2.1]
    exact d.trans (congrArg M.succ ((g _ h.zero_nat h.zero_ne_one).trans t).symm)
  obtain ⟨W,p,m,t,b,w⟩ := f
  refine ⟨W,flight_more h p s.1 nd m ?_,m,t,b,w⟩
  refine ⟨fun _ _ _ => rfl,.inr (.inl ⟨s.2.1,.inl ⟨?_,s.2.2.2.1.symm,rfl⟩⟩)⟩
  rw [s.2.2.1,b]
end Brief824.Degree

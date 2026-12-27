import AlgStride824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {x y z D : M.obj}

def weave (M : Sets.{u}) (D x y z : M.obj) :=
  real M z ∧ (∀ i, nat M i → M.app x i = M.app z (M.app D i)) ∧
    (∀ i, nat M i → M.app y i = M.app z (M.succ (M.app D i)))

include h
theorem affine_gap (d : affine M true D) :
    ∀ i, nat M i → ∀ j, M.mem j i → M.mem (M.succ (M.app D j)) (M.app D i) := by
  let q := Run.F.fetch 1 0 (.all (.imp (.mem 0 2)
    (Run.F.fetch 3 0 (Run.F.inc 0 (.mem 0 3)))))
  refine inductionNat h _ q (fun _ => D) ?_ (fun _ j => False.elim (h.empty_spec _ j)) ?_
  · intro i ni
    simp only [q,Run.F.fetch,some_ok,both_ok,cell_ok _ h,push,h.cell_app d.1 ni,Run.F.exists_at,
      all_ok,imp_ok,mem_ok,Run.F.inc_ok h _]
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro ji
    simp only [h.cell_app d.1 (h.lt_nat ni ji),Run.F.exists_at]
  intro i ni t j ji
  have e : M.app D (M.succ i) = M.succ (M.succ (M.app D i)) := d.2.2 i ni
  rw [e,h.succ_iff]
  rcases (h.succ_iff ..).mp ji with rfl|l
  · exact .inl rfl
  · exact .inr ((h.succ_iff ..).mpr (.inr (t j l)))

theorem affine_inj (d : affine M true D) {a b : M.obj} (na : nat M a) (nb : nat M b)
    (e : M.app D a = M.app D b) : a = b := by
  rcases h.omega_ord.2.2 _ _ na nb with eq|l|l
  · exact eq
  · have r := affine_gap h d b nb a l
    rw [e] at r
    exact False.elim (Address.not_lt h (d.1.2 _ nb).1 ((h.succ_iff ..).mpr (.inl rfl)) r)
  · have r := affine_gap h d a na b l
    rw [e] at r
    exact False.elim (Address.not_lt h (d.1.2 _ nb).1 ((h.succ_iff ..).mpr (.inl rfl)) r)

theorem affine_diff (d : affine M true D) {a b : M.obj} (na : nat M a) (nb : nat M b) :
    M.app D a ≠ M.succ (M.app D b) := by
  intro e
  rcases h.omega_ord.2.2 _ _ na nb with rfl|l|l
  · exact h.no_loop _ (show M.mem (M.app D a) (M.app D a) by
      exact (h.succ_iff ..).mpr (.inl rfl) |> fun t => Eq.mp
        (congrArg (M.mem (M.app D a)) e.symm) t)
  · have r := affine_gap h d b nb a l
    rw [e] at r
    have v := (h.succ_iff ..).mpr (Or.inl (rfl : M.app D b = M.app D b))
    have w := (h.succ_iff ..).mpr (.inr v)
    exact False.elim (Address.not_lt h (d.1.2 _ nb).1 w r)
  · exact h.no_loop _ (e.symm ▸ affine_gap h d a na b l : M.mem (M.app D a) (M.app D a))

theorem weave_exists (d : affine M true D) (rx : real M x) (ry : real M y) :
    ∃ z, weave M D x y z := by
  let p := someQ (both (.mem 0 2) (Run.F.fetch 3 0 (either
    (both (.eq 2 0) (cell 5 1 7)) (both (Path.F.inc 0 2) (cell 6 1 7)))))
  let s := push M.omega (push D (push x (push y fun _ => M.one)))
  obtain ⟨z,rz,r⟩ := h.characteristic p s
  have t (i) (ni : nat M i) :
      M.app z i = M.one ↔ ∃ k, nat M k ∧
      ((i = M.app D k ∧ M.app x k = M.one) ∨ (i = M.succ (M.app D k) ∧ M.app y k = M.one)) := by
    rw [r i ni]
    simp only [p,s,some_ok,both_ok,mem_ok,Run.F.fetch,either_ok,eq_ok,cell_ok _ h,push,
      Path.F.inc_ok h _,nat]
    apply exists_congr
    intro k
    refine and_congr_right fun nk => ?_
    simp only [h.cell_app d.1 nk,h.cell_app rx nk,h.cell_app ry nk,Run.F.exists_at]
  refine ⟨z,rz,?_,?_⟩
  · intro i ni
    have b := (d.1.2 i ni).1
    apply h.bit_present (rx.2 _ ni).1 (rz.2 _ b).1
    rw [t _ b]
    refine ⟨fun e => ⟨_,ni,.inl ⟨rfl,e⟩⟩,?_⟩
    rintro ⟨k,nk,⟨e,l⟩|⟨e,_⟩⟩
    · rwa [affine_inj h d ni nk e]
    exact False.elim (affine_diff h d ni nk e)
  · intro i ni
    have b := (d.1.2 i ni).1
    apply h.bit_present (ry.2 _ ni).1 (rz.2 _ (h.succ_nat b)).1
    rw [t _ (h.succ_nat b)]
    refine ⟨fun e => ⟨_,ni,.inr ⟨rfl,e⟩⟩,?_⟩
    rintro ⟨k,nk,⟨e,_⟩|⟨e,l⟩⟩
    · exact False.elim (affine_diff h d nk ni e.symm)
    rwa [affine_inj h d ni nk (Path.succ_inj h b (d.1.2 _ nk).1 e)]

theorem weave_projections (d : affine M true D) (w : weave M D x y z) :
    tle M x z ∧ tle M y z :=
  ⟨subsample h true false w.1 d w.2.1,subsample h true true w.1 d w.2.2⟩

theorem tle_upper (rx : real M x) (ry : real M y) :
    ∃ z, real M z ∧ tle M x z ∧ tle M y z := by
  obtain ⟨D,d⟩ := affine_exists h true
  obtain ⟨z,w⟩ := weave_exists h d rx ry
  exact ⟨z,w.1,weave_projections h d w⟩
end Brief824.Degree

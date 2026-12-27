import RN223PairLifts
open IU16410 IU823FO.Machine IU222FO
open IU823FO hiding row
noncomputable section
namespace IU223FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U : M.obj}
variable {B : M.obj}

theorem countable_range (g : M.obj) (h : ∀ x, M.mem x I → ∃ n : N M, read M g n.v = x) :
    CountableIn M I := by
  let P := fun x t => ∃ n : N M, t=n.v ∧ Smallest (fun j => read M g j.v = x) n
  let u := fun x => pick M.empty (P x)
  have d : V (base M) u := by
    apply V.pick (r:=P) (V.const _)
    unfold P Smallest
    fo
  let f := array M I u
  have w (x) (hx : M.mem x I) :
      ∃ n : N M, read M f x = n.v ∧ read M g n.v = x := by
    obtain ⟨n,b⟩ := least (P:=fun j => read M g j.v = x) (by fo) (h _ hx)
    refine ⟨n,(array_read (array_spec d) hx).trans ?_,b.1⟩
    apply pick_spec (p:=P x) ⟨n,rfl,b⟩
    rintro _ ⟨m,rfl,k⟩
    rw [k.eq b]
  refine ⟨f,?_,?_⟩
  · intro x hx
    obtain ⟨_,e,_⟩ := w _ hx
    rw [e]
    exact N.ok _
  intro x y hx hy e
  obtain ⟨n,t,b⟩ := w _ hx
  obtain ⟨m,v,s⟩ := w _ hy
  exact b.symm.trans ((congrArg (read M g) (t.symm.trans (e.trans v))).trans s)

def Under (M : Model.{u}) (F B r : M.obj) :=
  Rows M F r ∧ ∀ i, M.mem i F → Below M B (row M r i)

/-- Model-countability of the complete space of possible raw support
histories under a finite set of prescribed output degrees. This includes
nonstandard finite supports and nonstandard finite output sets. -/
theorem histories (h : FiniteIn M F) (b : FiniteIn M B) (g : DegreeSet M B) :
    ∃ A, CountableIn M A ∧ ∀ r, M.mem r A ↔ Under M F B r := by
  obtain ⟨n,t,v⟩ := h
  obtain ⟨l,s,k⟩ := lower_roster b g
  let pairAt := fun i : N M => M.ordered (read M t (lo i).v) (read M l (hi i).v)
  obtain ⟨e,u⟩ := seq_exists M (f:=pairAt) (by unfold pairAt; fu)
  obtain ⟨K,q⟩ := replace M.omega (f:=read M e) (by fo)
  have c : CountableIn M K := by
    apply countable_range e
    intro x hx
    obtain ⟨j,hj,rfl⟩ := (q _).mp hx
    exact ⟨⟨j,hj⟩,rfl⟩
  obtain ⟨Z,z⟩ := event_set F (E:=fun r => ∀ i, M.mem i F → Below M B (row M r i))
    (by unfold Below row; rn223)
  refine ⟨Z,countable_sub (heads_countable c) ?_,z⟩
  intro r hr
  obtain ⟨m,f⟩ := (z _).mp hr
  apply (head_spec M K r).mpr
  refine ⟨?_,fin_image ⟨n,t,v⟩ (f:=fun i => M.ordered i (row M r i).v)
    (by unfold row; rn223) m⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := (m _).mp hx
  obtain ⟨j,_,w⟩ := (v _).mp hi
  obtain ⟨o,p⟩ := (k _).mp (f _ hi)
  apply (q _).mpr
  refine ⟨_,(cp j o).ok,?_⟩
  rw [u]
  simp only [pairAt,lo_cp,hi_cp,w,seq_read s o p]

theorem support_history (s : Reads M I F a Y) :
    Typical M I (fun r => Under M F (single M (Output M I a Y r)) (restrict M F r)) := by
  apply (read_exact s).imp
  intro r _ t
  refine ⟨restricted _ _ _,?_⟩
  intro i hi
  obtain ⟨x,hx,k⟩ := ((t _).mp hi).2
  rw [restrict_at hi]
  exact ⟨x,single_mem.mpr hx,(join_r _ _).trans k⟩

end IU223FO

import SliceModel
import SliceNative
namespace IU872.ZF.To823
noncomputable section
universe u
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
variable {x y : V} {r : IU823FO.Real (face z)}
set_option maxHeartbeats 3500000

theorem reads_bit (a : Reads z r x) (i : V) (hi : E i z.ops.N) :
    E i r.v ↔ z.ops.App x i (z.ops.succ z.ops.zero) := by
  let j : IU823FO.N (face z) := ⟨i,hi⟩
  have bit := a.2 j
  rw [bit_value z r j] at bit
  by_cases e : E j.v r.v
  · rw [ite_eq_left e] at bit
    exact ⟨fun _ => bit,fun _ => e⟩
  · rw [ite_eq_right e] at bit
    exact ⟨fun u => (e u).elim,fun t => (z.model.succ_ne_zero
      (z.model.app_unique (z.model.space_iff.mp a.1) t bit)).elim⟩

theorem reads_graph (a : Reads z r x) :
    IU823FO.Graph (IU823FO.bit r) x := by
  intro t
  constructor
  · intro ht
    obtain ⟨i,b,hi,_,et⟩ := (z.model.space_iff.mp a.1).1 _ ht
    subst t
    let j : IU823FO.N (face z) := ⟨i,hi⟩
    have ib : z.ops.App x i b := ht
    rw [z.model.app_unique (z.model.space_iff.mp a.1) ib (a.2 j)]
    exact ⟨j,rfl⟩
  · rintro ⟨i,rfl⟩
    exact a.2 i

theorem reads_unique (a : Reads z r x) (b : Reads z r y) : x = y :=
  z.ext fun _ => (reads_graph z a _).trans (reads_graph z b _).symm

theorem graph_reads (a : IU823FO.Graph (IU823FO.bit r) x) : Reads z r x := by
  obtain ⟨y,b⟩ := real_tape z r
  have t : x = y := z.ext fun i => (a i).trans (reads_graph z b i).symm
  exact t.symm ▸ b

theorem reads_real_unique {s : IU823FO.Real (face z)} (a : Reads z r x)
    (b : Reads z s x) : r.v = s.v := by
  apply z.ext
  intro i
  constructor
  · intro t
    have hi := r.sub _ t
    exact (reads_bit z b i hi).mpr ((reads_bit z a i hi).mp t)
  · intro t
    have hi := s.sub _ t
    exact (reads_bit z a i hi).mpr ((reads_bit z b i hi).mp t)

/-- A graph in the model, onto the full original tape carrier. -/
theorem graph_transport :
    ∃ T, z.ops.Injects T (z.ops.pow z.ops.N) z.model.tape ∧
      (∀ x, E x z.model.tape → ∃ a, z.ops.App T a x) ∧
      ∀ (r : IU823FO.Real (face z)) x,
        z.ops.App T r.v x ↔ IU823FO.Graph (IU823FO.bit r) x := by
  let h := z.model
  let M := z.ops
  let p := fun a x => ∀ i, M.E i M.N → (M.E i a ↔ M.App x i (M.succ M.zero))
  have readOf (a x : V) (ha : E a (M.pow M.N)) (hx : E x h.tape) (ax : p a x) :
      Reads z ⟨a,h.pow.mp ha⟩ x := by
    let r : IU823FO.Real (face z) := ⟨a,h.pow.mp ha⟩
    obtain ⟨s,b⟩ := tape_real z hx
    have t : a = s.v := by
      apply z.ext
      intro i
      constructor
      · intro hi
        have u := h.pow.mp ha i hi
        exact (reads_bit z b _ u).mpr ((ax _ u).mp hi)
      · intro hi
        have u := s.sub i hi
        exact (ax _ u).mpr ((reads_bit z b _ u).mp hi)
    have e : r = s := by
      obtain ⟨v,hv⟩ := s
      change a = v at t
      subst v
      rfl
    change Reads z r x
    rw [e]
    exact b
  obtain ⟨T,ft,c⟩ := h.function (M.pow M.N) h.tape p (by unfold p; zf_form) (by
    intro a ha
    obtain ⟨x,b⟩ := real_tape z ⟨a,h.pow.mp ha⟩
    exact ⟨x,b.1,reads_bit z b,fun y hy ay => reads_unique z (readOf a y ha hy ay) b⟩)
  refine ⟨T,⟨ft,?_⟩,?_,?_⟩
  · intro a b x ax bx
    obtain ⟨ha,hx,ax⟩ := (c _ _).mp ax
    obtain ⟨hb,_,bx⟩ := (c _ _).mp bx
    exact reads_real_unique z (readOf a x ha hx ax) (readOf b x hb hx bx)
  · intro x hx
    obtain ⟨r,xr⟩ := tape_real z hx
    exact ⟨r.v,(c _ _).mpr ⟨h.pow.mpr r.sub,hx,reads_bit z xr⟩⟩
  · intro r x
    constructor
    · intro v
      obtain ⟨ha,hx,c'⟩ := (c _ _).mp v
      exact reads_graph z (r:=r) (readOf _ _ ha hx c')
    · intro g
      have b := graph_reads z g
      exact (c _ _).mpr ⟨h.pow.mpr r.sub,b.1,reads_bit z b⟩

end
end IU872.ZF.To823

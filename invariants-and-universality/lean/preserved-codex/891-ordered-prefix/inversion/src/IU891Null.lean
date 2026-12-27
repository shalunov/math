import IU891Window

/-! At level k+m, compress each accepted word into m bits. If the window
begins after p, copy bits 0 through p into the window, put a single mark at p,
retain the other bits after p, then drop the first k places. The location
of the first retained mark determines p even for overlapping windows. -/
open IU16410 IU823FO IU823FO.Machine IU881 Classical
noncomputable section
namespace IU891
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def mark (M : Model.{u}) (x : M.obj) (b p i : N M) :=
  i = p ∨ (p < i ∧
    ((∃ j, j ≤ p ∧ place b p j = i ∧ M.mem j.v x) ∨
      ((¬ ∃ j, j ≤ p ∧ place b p j = i) ∧ M.mem i.v x)))

variable {t : Real M} {b p l i j k m : N M} {x y : M.obj}

theorem early (h : i ≤ p) : mark M x b p i ↔ i = p :=
  ⟨fun a => a.resolve_right (fun g => nlt h g.1),Or.inl⟩

theorem moved (h : j ≤ p) : mark M x b p (place b p j) ↔ M.mem j.v x := by
  unfold mark
  rw [or_iff_right (Ne.symm (ne_of_lt (place_late _ _ _))),
      and_iff_right (place_late _ _ _)]
  constructor
  · rintro (⟨r,_,e,g⟩|⟨g,_⟩)
    · obtain rfl := place_inj e
      exact g
    · exact (g ⟨_,h,rfl⟩).elim
  · intro g
    exact .inl ⟨_,h,rfl,g⟩

theorem unmoved (h : p < i) (a : ¬ ∃ j, j ≤ p ∧ place b p j = i) :
    mark M x b p i ↔ M.mem i.v x := by
  unfold mark
  rw [or_iff_right (Ne.symm (ne_of_lt h)),and_iff_right h,and_iff_right a]
  exact ⟨fun d => d.resolve_left (fun ⟨r,u,e,_⟩ => a ⟨r,u,e⟩),Or.inr⟩

def compactWord (M : Model.{u}) (x : M.obj) (b k m p : N M) :=
  IU881.cut M m.v fun i => mark M x b p (plus k (asN M i))

theorem markD {g : Γ → M.obj} {u v : Γ → N M} (b : N M)
    (a : V A g) (d : Num A u) (e : Num A v) :
    D A fun r => mark M (g r) b (u r) (v r) := by
  unfold mark place window
  fd

theorem compactV {g : Γ → M.obj} {u : Γ → N M} (b k m : N M)
    (a : V A g) (d : Num A u) :
    V A fun r => compactWord M (g r) b k m (u r) :=
  vcut (V.const _) (markD b a.up d.up ((Num.const _).add (Num.norm (V.last _))))

theorem compact_mem (i : M.obj) :
    M.mem i (compactWord M x b k m p) ↔
      M.mem i m.v ∧ mark M x b p (plus k (asN M i)) :=
  mem_cut _ (markD _ (V.const _) (Num.const _) ((Num.const _).add (Num.norm (V.root _)))) _

theorem same_marks (e : compactWord M x b k m p = compactWord M y b k m l)
    (low : k ≤ i) (high : i < plus k m) : mark M x b p i ↔ mark M y b l i := by
  obtain ⟨r,hr,rfl⟩ := (split_sum _ _ _ high).resolve_left (nlt low)
  have h : M.mem r.v (compactWord M x b k m p) ↔
      M.mem r.v (compactWord M y b k m l) := by rw [e]
  rwa [compact_mem,compact_mem,asN_v,and_iff_right (show M.mem r.v m.v from hr),
    and_iff_right (show M.mem r.v m.v from hr)] at h

theorem read_marker (e : compactWord M x b k m p = compactWord M y b k m l)
    (u : Fits t b k (plus k m) p x) : l ≤ p := by
  apply (total l p).resolve_right
  intro lt
  have h := same_marks e u.1 (trans (place_late _ _ _) u.2.1)
  exact ne_of_lt lt ((early (le_of_lt lt)).mp (h.mp ((early (refl p)).mpr rfl)))

theorem read_data (e : compactWord M x b k m p = compactWord M y b k m p)
    (u : Fits t b k (plus k m) p x) (v : Fits t b k (plus k m) p y)
    (hi : i < plus k m) : M.mem i.v x ↔ M.mem i.v y := by
  rcases total i p with a|a
  · have f := same_marks e (ll u.1 (le_of_lt (place_late b p i)))
      (llt (place_mono _ _ a) u.2.1)
    rwa [moved a,moved a] at f
  by_cases q : ∃ j, j ≤ p ∧ place b p j = i
  · obtain ⟨j,hj,rfl⟩ := q
    exact (u.2.2 j hj).trans (v.2.2 j hj).symm
  · have f := same_marks e (ll u.1 (le_of_lt a)) hi
    rwa [unmoved a q,unmoved a q] at f

theorem compact_inj (e : compactWord M x b k m p = compactWord M y b k m l)
    (sx : M.sub x (plus k m).v) (sy : M.sub y (plus k m).v)
    (u : Fits t b k (plus k m) p x) (v : Fits t b k (plus k m) l y) : x = y := by
  obtain rfl := anti (read_marker e.symm v) (read_marker e u)
  apply M.ext
  intro z
  constructor
  · intro hz
    obtain ⟨i,rfl,hi⟩ := Slots.nat_covered sx hz
    exact (read_data e u v hi).mp hz
  · intro hz
    obtain ⟨i,rfl,hi⟩ := Slots.nat_covered sy hz
    exact (read_data e u v hi).mpr hz

theorem budget_opens (t : Real M) (b k : N M) : budget M (opens t b k) k := by
  intro m
  let n := plus k m
  let g := fun w => compactWord M w b k m (firstHit t b k n w)
  have d : V (base M) g := compactV _ _ _ (V.root _) (firstV _ _ _ _ (V.root _))
  let f := graphOn M (M.power n.v) g
  have e (w) (hw : seen M (opens t b k) w n) : read M f w = g w :=
    rd_graph d ((M.power_spec _ _).mpr hw.1)
  refine ⟨f,fun w hw => ?_,fun w y hw hy he => ?_⟩
  · rw [e _ hw]
    exact fun _ u => ((compact_mem _).mp u).1
  · rw [e _ hw,e _ hy] at he
    exact compact_inj he hw.1 hy.1 (first_spec hw) (first_spec hy)

theorem fair_avoids (t : Real M) (b : N M) :
    Fair M (fun z => ¬ Often (row M z b) t) := by
  intro k
  exact ⟨_,budget_opens t b k,fun z h => covered z (Classical.byContradiction h) k⟩

end IU891

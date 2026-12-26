import IU622Conflict
open IU16410 IU823FO Classical IU622F
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622Join
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

variable {mode : IU622.Mode}

def AvoidRows (L : IU622.Data (native M) mode) (W : M.obj) :=
  ∀ x y i, (native M).Map x (1 : N M).v L.C → M.mem y L.C → M.mem i L.κ →
    M.atPair (read M L.E i) (read M x M.empty) y →
      ∃ j, ∀ w, Cell W 1 j w → ¬ Rect M 1 x y w

theorem row_table (ad : AD M) (L : IU622.Data (native M) mode) :
    ∃ W, Dense (M:=M) W ∧ AvoidRows L W := by
  obtain ⟨a,d,s⟩ := all_conflicts ad L
  let p := fun z => ∃ m j w : N M, z = M.ordered (cp m j).v w.v ∧
    (m = 1 → Signal a j w)
  have t : D (base M) p := by unfold p Signal; fd
  obtain ⟨W,q⟩ := sep (M.power (M.power M.omega)) t
  have e (m j w : N M) : Cell W m j w ↔ (m = 1 → Signal a j w) := by
    constructor
    · intro c
      obtain ⟨_,m',j',w',eq,h⟩ := (q _).mp c
      obtain ⟨z,u⟩ := op_inj eq
      obtain ⟨rfl,rfl⟩ := cp_inj (N.ext z)
      have v : w = w' := N.ext u
      subst w'
      exact h
    · exact fun h => (q _).mpr ⟨nat_pair_bound _ _,m,j,w,rfl,h⟩
  refine ⟨W,?_,?_⟩
  · intro m j v
    by_cases hm : m = 1
    · subst m
      obtain ⟨w,r,g⟩ := d j v
      exact ⟨w,(e _ _ _).mpr (fun _ => r),g⟩
    · exact ⟨v,(e _ _ _).mpr (fun eq => (hm eq).elim),fun _ _ => Pre.refl _⟩
  · intro x y i hx hy hi h
    obtain ⟨j,k⟩ := s x y hx hy ⟨i,hi,h⟩
    exact ⟨j,fun w hw => k w ((e _ _ _).mp hw rfl)⟩

theorem triple_table (ad : AD M) (H : IU622.Data (native M) .hc)
    (L : IU622.Data (native M) .tagged) :
    ∃ W, AvoidanceCode H W ∧ AvoidanceCode L W ∧ AvoidRows H W := by
  obtain ⟨A,a⟩ := four_unions H ad (ordered_unions ad H.cantor) (countable_KU ad H.cantor)
  obtain ⟨B,b⟩ := four_unions L ad (ordered_unions ad L.cantor) (countable_KU ad L.cantor)
  obtain ⟨R,d,r⟩ := row_table ad H
  obtain ⟨T,h,f,g⟩ := zip_codes a.1 b.1
  obtain ⟨W,u,v,w⟩ := zip_codes h d
  refine ⟨W,include_code (include_code a h 0 f) u 0 v,
    include_code (include_code b h 1 g) u 0 v,?_⟩
  intro x y i hx hy hi e
  obtain ⟨j,k⟩ := r x y i hx hy hi e
  exact ⟨cp 1 j,fun z hz => k z (w _ _ _ hz)⟩

/-- Registration of a last coordinate outside the actual finite range,
even if it belongs to the same copy as the other entries. -/
theorem outside_range {B W : M.obj} (g : Generic M W B) {m : N M}
    {x y : M.obj} (hx : (native M).Map x m.v B) (inj : (native M).InjOn x m.v)
    (hy : M.mem y B) (out : ∀ i, M.mem i m.v → read M x i ≠ y) (j : N M) :
    ∃ w, Cell W m j w ∧ Rect M m x y w := by
  obtain ⟨t,ht,sub,last⟩ := IU622.extend (zf M) hx hy
  have endval : read M t m.v = y := (IU622.value (zf M) ht last).2.symm
  have old (i) (hi : M.mem i m.v) : read M t i = read M x i :=
    (IU622.value (zf M) ht (sub _ (hx.2 _ hi).2)).2.symm
  have inj' : (native M).InjOn t (S m).v := by
    intro a b ha hb eq
    change read M t a = read M t b at eq
    rcases (IU622.mem_succ (zf M) _ _).mp ha with u|rfl <;>
      rcases (IU622.mem_succ (zf M) _ _).mp hb with v|rfl
    · exact inj _ _ u v ((old _ u).symm.trans (eq.trans (old _ v)))
    · exact (out _ u ((old _ u).symm.trans (eq.trans endval))).elim
    · exact (out _ v ((old _ v).symm.trans (eq.symm.trans endval))).elim
    · rfl
  obtain ⟨w,hw,h⟩ := g m j t ht inj'
  refine ⟨w,hw,fun i hi => ?_,?_⟩
  · rw [← old i.v hi]; exact h i (ltS.mpr (.inr hi))
  · rw [← endval]; exact h m (next _)

def UniqueRows (L : IU622.Data (native M) mode) (B : M.obj) :=
  ∀ i x y, M.mem i L.κ → M.mem x B → M.mem y B → M.atPair (read M L.E i) x y → x = y

theorem unique_on_generic {B W : M.obj} {L : IU622.Data (native M) mode}
    (g : Generic M W B) (sub : M.sub B L.C) (r : AvoidRows L W) : UniqueRows L B := by
  intro i x y hi hx hy e
  apply Classical.byContradiction
  intro ne
  obtain ⟨t,m,_,atX⟩ := IU622.extend (zf M) (IU622.empty_map (zf M) B) hx
  have val : read M t M.empty = x := (IU622.value (zf M) m atX).2.symm
  have single (a) (ha : M.mem a M.one) : a = M.empty :=
    ((IU622.mem_succ (zf M) _ _).mp ha).elim (fun h => (M.empty_spec _ h).elim) id
  have inj : (native M).InjOn t M.one :=
    fun a b ha hb _ => (single a ha).trans (single b hb).symm
  have out : ∀ a, M.mem a M.one → read M t a ≠ y := by
    intro a ha
    rwa [single a ha,val]
  obtain ⟨j,h⟩ := r t y i (IU622.enlarge m sub) (sub _ hy) hi (by rwa [val])
  obtain ⟨w,k,b⟩ := outside_range (m:=1) g m inj hy out j
  exact h w k b

end IU622Join

import IU222Sections
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

variable {I J F G : M.obj}

def Head (M : Model.{u}) (I F : M.obj) := M.sub F I ∧ FiniteIn M F

theorem empty_fin (M : Model.{u}) : FiniteIn M M.empty :=
  ⟨0,M.empty,fun _ => ⟨fun h => (M.empty_spec _ h).elim,fun ⟨_,h,_⟩ => (lt0 _ h).elim⟩⟩

theorem fin_image (h : FiniteIn M F) {f : M.obj → M.obj} (d : V (base M) f)
    (e : ∀ z, M.mem z G ↔ ∃ y, M.mem y F ∧ z = f y) : FiniteIn M G := by
  obtain ⟨n,t,k⟩ := h
  obtain ⟨g,hg⟩ := replace F ((V.root _).ord d)
  have d' : ArrayOf M F f g := hg
  obtain ⟨s,hs⟩ := seq_exists M (f:=fun i => read M g (read M t i.v)) (by fo)
  refine ⟨n,s,fun z => (e z).trans ?_⟩
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi,rfl⟩ := (k _).mp hy
    exact ⟨i,hi,(hs i).trans (array_read d' hy)⟩
  · rintro ⟨i,hi,rfl⟩
    have hy := (k _).mpr ⟨i,hi,rfl⟩
    exact ⟨_,hy,(hs i).trans (array_read d' hy)⟩

theorem fin_sub (h : FiniteIn M F) (u : M.sub G F) : FiniteIn M G := by
  by_cases he : ∃ x, M.mem x G
  · obtain ⟨x,hx⟩ := he
    apply fin_image h (f:=fun y => if M.mem y G then y else x) (by fu)
    intro z
    constructor
    · exact fun hz => ⟨z,u z hz,(ite_eq_left hz).symm⟩
    · rintro ⟨y,_,rfl⟩
      split
      next hy => exact hy
      next => exact hx
  · have z := M.ext G M.empty (fun x => ⟨fun hx => (he ⟨x,hx⟩).elim,
      fun hx => (M.empty_spec _ hx).elim⟩)
    exact z.symm ▸ empty_fin M

theorem countable_sub (h : CountableIn M I) (u : M.sub J I) : CountableIn M J := by
  obtain ⟨f,v,e⟩ := h
  exact ⟨f,fun i hi => v i (u i hi),fun i j hi hj => e i j (u i hi) (u j hj)⟩

theorem countable_omega (M : Model.{u}) : CountableIn M M.omega := by
  have e (i) (hi : M.mem i M.omega) :=
    array_read (array_spec (V.root M)) hi
  exact ⟨_,fun i hi => by rw [e _ hi]; exact hi,fun i j hi hj => by rw [e i hi,e j hj]; exact id⟩

def RunsThrough (M : Model.{u}) (F t : M.obj) (n : N M) :=
  ∀ z, M.mem z F ↔ ∃ j, j < n ∧ read M t j.v = z

def Names (M : Model.{u}) (f F : M.obj) (c : N M) :=
  ∃ (n : N M) (t : M.obj), RunsThrough M F t n ∧
    c = cp n (history (fun i => asN M (read M f (read M t i.v))) (fun i => asN M (read M f (read M t i.v))) n)

theorem d_names {f g : Γ → M.obj} {i : Γ → N M} (u : V A f) (v : V A g) (e : Num A i) :
    D A (fun t => Names M (f t) (g t) (i t)) := by
  unfold Names RunsThrough
  repeat' first | with_reducible apply Num.history | fu1
  all_goals unfold FnV; fu

theorem names_unique {f : M.obj} {c : N M}
    (p : ∀ i, M.mem i I → M.mem (read M f i) M.omega)
    (q : ∀ i j, M.mem i I → M.mem j I → read M f i = read M f j → i=j)
    (u : M.sub F I) (v : M.sub G I) (r : Names M f F c) (s : Names M f G c) : F = G := by
  obtain ⟨n,t,h,rfl⟩ := r
  obtain ⟨m,l,k,a⟩ := s
  obtain ⟨rfl,e⟩ := cp_inj a
  have inside (w : M.obj) : Inside (fun i => asN M (read M f (read M w i.v))) :=
    graph_exists (by fo)
  have eq (i) (hi : i < n) : read M t i.v = read M l i.v := by
    have b := u _ ((h _).mpr ⟨i,hi,rfl⟩)
    have d := v _ ((k _).mpr ⟨i,hi,rfl⟩)
    apply q _ _ b d
    have z := ((history_exact (inside t) (inside t) (inside l) (inside l) n).mp e i hi).1
    have a1 := congrArg N.v z
    simpa only [asN,p _ b,p _ d,dite_eq_left] using a1
  apply M.ext
  intro z
  rw [h,k]
  exact ⟨fun ⟨i,hi,r⟩ => ⟨i,hi,(eq i hi).symm.trans r⟩,
    fun ⟨i,hi,r⟩ => ⟨i,hi,(eq i hi).trans r⟩⟩

def heads (M : Model.{u}) (I : M.obj) :=
  pick M.empty (fun A => ∀ F, M.mem F A ↔ Head M I F)

theorem head_spec (M : Model.{u}) (I F : M.obj) :
    M.mem F (heads M I) ↔ Head M I F := by
  obtain ⟨b,h⟩ := sep (M.power I) (p:=FiniteIn M) (by fc)
  have hb : ∀ F, M.mem F b ↔ Head M I F := fun x => (h x).trans
    (and_congr_left fun _ => M.power_spec _ _)
  rw [heads,pick_spec hb (fun _ e => M.ext _ _ (fun z => (e z).trans (hb z).symm))]
  exact hb F

theorem heads_countable (c : CountableIn M I) : CountableIn M (heads M I) := by
  obtain ⟨f,p,q⟩ := c
  let P := fun F z => ∃ n : N M, z=n.v ∧ Smallest (Names M f F) n
  let enc := fun F => pick M.empty (P F)
  have d : V (base M) enc := by
    apply V.pick (r:=P) (V.const _)
    unfold P Smallest
    repeat' first | with_reducible apply d_names | fo1
  let g := array M (heads M I) enc
  have e (F) (h : M.mem F (heads M I)) : ∃ n : N M, read M g F = n.v ∧ Names M f F n := by
    obtain ⟨n,t,v⟩ := ((head_spec _ _ _).mp h).2
    obtain ⟨a,ha⟩ := least (P:=Names M f F) (d_names (V.const _) (V.const _) (by fo))
      ⟨_,n,t,v,rfl⟩
    refine ⟨a,(array_read (array_spec d) h).trans ?_,ha.1⟩
    apply pick_spec (p:=P F) ⟨a,rfl,ha⟩
    rintro _ ⟨b,rfl,hb⟩
    rw [hb.eq ha]
  refine ⟨g,?_,?_⟩
  · intro i hi
    obtain ⟨n,h,_⟩ := e _ hi
    rw [h]; exact n.ok
  · intro i j hi hj eq
    obtain ⟨n,h,b⟩ := e _ hi
    obtain ⟨m,k,a⟩ := e _ hj
    obtain rfl := N.ext (h.symm.trans (eq.trans k))
    exact names_unique p q ((head_spec _ _ _).mp hi).1 ((head_spec _ _ _).mp hj).1 b a

end IU222FO

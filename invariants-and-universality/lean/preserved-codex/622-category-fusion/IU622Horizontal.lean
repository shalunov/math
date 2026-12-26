import IU622Response
open IU16410 IU823FO Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622F
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

def LargeBox (M : Model.{u}) (C : M.obj) (m : N M) (R : M.obj → M.obj → Prop) :=
  ∃ v a, DenseAt m a ∧ ∀ x y, Chosen M C m x y → Rect M m x y v → Meets M m a x y → R x y

theorem blank_rect (x y : M.obj) (m : N M) : Rect M m x y (blank m) := by
  constructor
  · intro i hi k hk
    rw [blank_i (ltS.mpr (le_of_lt hi)),lo_zero] at hk
    exact (lt0 _ hk).elim
  · intro k hk
    rw [blank_i (next m),lo_zero] at hk
    exact (lt0 _ hk).elim

/-- The local form of Baire regularity used for Kuratowski–Ulam.
The payoff set and both winning strategies are quantified internally. -/
theorem category_case (ad : AD M) {C : M.obj} (hc : CantorDomain M C)
    (G z : M.obj) (m : N M) :
    Small M C m (fiber M G z) ∨ LargeBox M C m (fiber M G z) := by
  rcases determined ad (target_d C G z m) with ⟨s,h⟩|⟨s,h⟩
  · obtain ⟨a,d,e⟩ := response_real True s m
    refine .inr ⟨before True s m (start m),a,d,?_⟩
    intro x y xy init hit
    obtain ⟨p,q,hp,hq,st,out⟩ := plays_point init (by
      intro r
      obtain ⟨w,hw,t⟩ := hit r
      exact ⟨w,(e _ _).mp hw,t⟩)
    obtain ⟨x',y',v,u,R⟩ := (h _ _ hp hq st).mpr trivial
    obtain ⟨rfl,rfl⟩ := yields_unique hc hp hq xy v out u
    exact R
  · obtain ⟨a,d,e⟩ := response_real False s m
    refine .inl ⟨a,d,?_⟩
    intro x y hx hy t
    apply Classical.byContradiction
    intro neg
    have init : Rect M m x y (before False s m (start m)) := by
      simpa only [before,start,side,ite_false,hi_cp] using blank_rect x y m
    obtain ⟨p,q,hp,hq,st,out⟩ := plays_point init (by
      intro r
      apply Classical.byContradiction
      intro l
      exact neg ⟨r,fun w hw hw' => l ⟨w,(e _ _).mp hw,hw'⟩⟩)
    exact (h _ _ hp hq st).mp ⟨x,y,⟨hx,hy⟩,out,t⟩

def refineBox (a : Real M) (m j v : N M) :=
  least (fun w => Signal a j w ∧ ∀ i, i < S m → Pre (look v i) (look w i))

theorem box_spec {a : Real M} {m : N M} (d : DenseAt m a) (j v : N M) :
    Signal a j (refineBox a m j v) ∧
    ∀ i, i < S m → Pre (look v i) (look (refineBox a m j v) i) := by
  exact (least_spec (P:=fun w => Signal a j w ∧ ∀ i, i < S m → Pre (look v i) (look w i))
    (by unfold Signal; fpure) (d j v)).1

theorem box_num (a : Real M) (m : N M) (b : Num A i) (v : Num A j) :
    Num A (fun s => refineBox a m (i s) (j s)) := by
  unfold refineBox
  apply numLeast
  unfold Signal; fpure

def bundle (m g v : N M) :=
  tab (S m) (fun i => if i < m then look g i else v)
theorem bundle_num (m : N M) (x : Num A i) (y : Num A j) :
    Num A (fun s => bundle m (i s) (j s)) := by
  unfold bundle
  apply Num.tab (Num.const _)
  unfold FnV; fw

theorem bundle_left {m i : N M} (g v : N M) (hi : i < m) :
    look (bundle m g v) i = look g i := by
  unfold bundle
  rw [look_tab (a:=fun k => if k < m then look g k else v) (graph_exists (by fw))
      (ltS.mpr (le_of_lt hi)),ite_eq_left hi]

theorem bundle_right (m g v : N M) : look (bundle m g v) m = v := by
  unfold bundle
  rw [look_tab (a:=fun k => if k < m then look g k else v) (graph_exists (by fw))
      (next m),ite_eq_right (ir _)]

/-- At stage (j,v) meet the j-th open test with v prescribed in the last
coordinate. Retain the refined horizontal part. -/
def horizStep (a : Real M) (m k g : N M) :=
  act m (refineBox a m (lo k) (bundle m g (IU823FO.hi k))) (blank m)
def horiz (a : Real M) (m v : N M) := iter v (horizStep a m)
def coord (a : Real M) (m v i k : N M) := look (horiz a m v k) i

theorem step_horiz (a : Real M) (m : N M) : Step (horizStep a m) := by
  intro Γ A i j x y
  exact numAct (Num.const m) (box_num a m x.lo (bundle_num _ y x.hi)) (Num.const _)

theorem horiz_num (a : Real M) (m v : N M) (x : Num A i) : Num A (fun s => horiz a m v (i s)) := by
  unfold horiz
  apply Num.iter (Num.const _) x
  apply step_horiz <;> fo

theorem coord_chain {m : N M} {a : Real M} (d : DenseAt m a) (v : N M)
    {i : N M} (hi : i < m) : Chain (coord a m v i) := by
  have p : ∀ k, Pre (coord a m v i k) (coord a m v i (S k)) ∧
      lo (coord a m v i k) < lo (coord a m v i (S k)) := by
    intro k
    let g := horiz a m v k
    let w := refineBox a m (lo k) (bundle m g (IU823FO.hi k))
    have b := (box_spec d (lo k) (bundle m g (IU823FO.hi k))).2 i (ltS.mpr (le_of_lt hi))
    rw [bundle_left _ _ hi] at b
    have t : coord a m v i (S k) = put (look w i) (look (blank m) i) := by
      unfold coord horiz
      rw [iter_succ _ (step_horiz a m)]; exact act_i w (blank m) (ltS.mpr (le_of_lt hi))
    rw [t]
    exact ⟨b.trans (prePut _ _),llt b.1 (grow _ _)⟩
  exact ⟨graph_exists (Num.look (horiz_num a m v (by fo)) (Num.const _)),fun k => (p k).2,fun k => (p k).1⟩

def row (a : Real M) (m v i : N M) := cantor (tape (lim (coord a m v i)))

theorem row_v (a : Real M) (m v : N M) (x : Num A i) : V A (fun s => row a m v (i s)) := by
  unfold row cantor
  apply FnV.graph
  apply RV.bit
  apply FnV.tape
  unfold FnV lim coord
  apply Num.look
  · apply Num.look
    · apply horiz_num; fo
    · fo
  · fo

theorem horizontal {m : N M} {a : Real M} (d : DenseAt m a) {C : M.obj}
    (hc : CantorDomain M C) (v : N M) :
    ∃ x, (native M).Map x m.v C ∧
      (∀ i, i < m → Fits M (read M x i.v) (look v i)) ∧
      ∀ j u, (∀ i, i < m → Fits M (read M x i.v)
        (look (refineBox a m j (bundle m (horiz a m v (cp j u)) u)) i)) := by
  obtain ⟨x,h⟩ := IU823FO.replace m.v
    (f:=fun i => M.ordered i (row a m v (asN M i))) (by
      apply V.ord (V.root M)
      apply row_v; fo)
  have map : (native M).Map x m.v C := by
    apply (IU622.graph_iff (zf M) _ _ _).mp
    constructor
    · intro z hz
      obtain ⟨i,hi,e⟩ := (h _).mp hz
      exact ⟨_,_,hi,e⟩
    · intro i hi
      refine ⟨_,(hc _).mpr (cantor_ok (tape (lim (coord a m v (asN M i))))),
        (h _).mpr ⟨i,hi,rfl⟩,?_⟩
      intro y hy
      obtain ⟨k,_,e⟩ := (h _).mp hy
      obtain ⟨rfl,t⟩ := op_inj e
      exact t
  have fit : ∀ i, i < m → ∀ k, Fits M (read M x i.v) (coord a m v i k) := by
    intro i hi k
    have eq : read M x i.v = row a m v i := by
      have e := (IU622.value (zf M) map (x:=i.v) (y:=row a m v (asN M i.v))
        ((h _).mpr ⟨i.v,hi,rfl⟩)).2.symm
      rwa [asN_v] at e
    have ch := coord_chain d v hi
    have ins : Inside (lim (coord a m v i)) := by
      obtain ⟨z,e⟩ := ch.internal.repr
      rw [e]; apply graph_exists; unfold lim; fw
    intro j hj
    rw [eq,row,(cantor_graph _).fun_eq,ins.bit_tape,ch.readout hj]
  refine ⟨x,map,?_,?_⟩
  · intro i hi
    have p := fit i hi 0
    unfold coord horiz at p
    rwa [iter_zero _ (step_horiz a m)] at p
  · intro j u i hi
    have p := fit i hi (S (cp j u))
    unfold coord horiz at p
    rw [iter_succ _ (step_horiz a m),horizStep,lo_cp,hi_cp,act_i _ _ (ltS.mpr (le_of_lt hi))] at p
    exact fits_pre p (prePut _ _)

end IU622F

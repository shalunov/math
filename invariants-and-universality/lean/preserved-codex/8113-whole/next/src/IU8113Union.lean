import IU8113Pull

open IU16410 IU823FO IU821FO IU8111 Classical
noncomputable section
namespace IU8113
universe u
variable {M : Model.{u}} {F I : M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000


variable {H : M.obj} {f : Fn M} {U W : Real M}
def Summable (M : Model.{u}) (H : M.obj) :=
  ∀ i w, Cap (entry M H (cp i w)) (S (S i)) 1

def Blend (M : Model.{u}) (H : M.obj) (f : Fn M) (U : Real M) :=
  ∀ n x, stage U 0 n x ↔ ∃ i, i<n ∧ stage (entry M H (cp i (f i))) 0 n x

def Partial (M : Model.{u}) (H : M.obj) (w : N M) (U : Real M) :=
  ∀ n x, stage U 0 n x ↔ ∃ i, i<n ∧ i<lo w ∧
    stage (entry M H (cp i (look w i))) 0 n x

theorem blend_open (H : M.obj) (h : Inside f) : ∃ U, Blend M H f U := by
  let P := fun w => ∃ i, i<lo w ∧ stage (entry M H (cp i (f i))) 0 (lo w) (unword w)
  obtain ⟨U,e⟩ := mark_set (M:=M) (fun _ => P) (by
    apply D.exN
    let w := (Num.norm (V.root M)).hi.up
    let i := Num.norm (V.last (base M))
    exact (i.lt w.lo).and (stageD (entryD (V.const H) (i.cp ((FnV.fixed h).call i)))
      (Num.const _) w.lo (unwordD w)))
  refine ⟨U,fun n x => ⟨?_,?_⟩⟩
  · rintro ⟨w,l,a,b⟩
    obtain ⟨i,r,t⟩ := (e _ _).mp a
    exact ⟨i,tll r l,stage_mono l _ (stageL _ _ _ _ _ ((unword_cyl _).same b) t)⟩
  rintro ⟨i,r,t⟩
  refine ⟨_,?_,(e _ _).mpr ⟨i,?_,?_⟩,own x n⟩
  · rw [Cyl,lo_tab]; exact refl _
  · rwa [Cyl,lo_tab]
  rw [show lo (Cyl x n) = n from lo_tab _ _]
  exact stageL _ _ _ _ _ (agreeCyl (unword_cyl _)) t

theorem partials (ad : AD M) (H : M.obj) :
    ∃ G, ∀ w, Partial M H w (entry M G w) := by
  apply real_choice (P:=Partial M H) ad
  · intro Γ A i x a b
    apply D.allN
    apply D.allR
    let n := (Num.norm (V.last A)).up
    let r := RV.view (V.last A.up)
    apply D.iff (stageD b.up.up (Num.const _) n r)
    apply D.exN
    let j := Num.norm (V.last A.up.up)
    let w := a.up.up.up
    exact (j.lt n.up).and ((j.lt w.lo).and (stageD
      (entryD (V.const H) (j.cp (w.look j))) (Num.const _) n.up r.up))
  intro w
  let P := fun t => ∃ i, i<lo t ∧ i<lo w ∧ stage
    (entry M H (cp i (look w i))) 0 (lo t) (unword t)
  obtain ⟨U,e⟩ := mark_set (M:=M) (fun _ => P) (by
    apply D.exN
    let v := (Num.norm (V.root M)).hi.up
    let i := Num.norm (V.last (base M))
    exact (i.lt v.lo).and ((i.lt (Num.const _)).and
      (stageD (entryD (V.const H) (i.cp ((Num.const w).look i)))
        (Num.const _) v.lo (unwordD v))))
  refine ⟨U,fun n x => ⟨?_,?_⟩⟩
  · rintro ⟨t,l,a,b⟩
    obtain ⟨i,r,g,d⟩ := (e _ _).mp a
    exact ⟨i,tll r l,g,stage_mono l _ (stageL _ _ _ _ _ ((unword_cyl _).same b) d)⟩
  rintro ⟨i,r,g,d⟩
  refine ⟨_,?_,(e _ _).mpr ⟨i,?_,g,?_⟩,own x n⟩
  · rw [Cyl,lo_tab]; exact refl _
  · rwa [Cyl,lo_tab]
  rw [show lo (Cyl x n) = n from lo_tab _ _]
  exact stageL _ _ _ _ _ (agreeCyl (unword_cyl _)) d

theorem blend_covers (h : Blend M H f U) (i : N M) (x : Real M)
    (v : OpenAt (entry M H (cp i (f i))) 0 x) : OpenAt U 0 x := by
  obtain ⟨n,t⟩ := (covered _ _ _).mp v
  exact stage_open _ ((h (plus (S i) n) x).mpr ⟨i,Sle.mp (leP _ _),stage_mono (leQ _ _) _ t⟩)

theorem partial_sub {m : N M} (d : Inside f) (v : Blend M H f U)
    (p : Partial M H (tab m f) W) (n : N M) (x : Real M) (a : stage W 0 n x) :
    stage U 0 n x := by
  obtain ⟨i,l,j,t⟩ := (p _ _).mp a
  rw [lo_tab] at j
  rw [look_tab d j] at t
  exact (v _ _).mpr ⟨i,l,t⟩

theorem partial_exact (d : Inside f) (v : Blend M H f U)
    (m : N M) (p : Partial M H (tab m f) W) :
    ∀ x, stage W 0 m x ↔ stage U 0 m x := by
  refine fun x => ⟨partial_sub d v p m x,fun h => ?_⟩
  obtain ⟨i,l,j⟩ := (v _ _).mp h
  exact (p _ _).mpr ⟨i,l,by rwa [lo_tab],by rwa [look_tab d l]⟩

theorem blend_tail (s : Summable M H) (h : Inside f) (v : Blend M H f U)
    (m n : N M) (p : Partial M H (tab m f) W) :
    stretch (size (Gap U W n n) n) (S m) ≤ pow n := by
  let P := fun j => Hit (entry M H (cp (plus m j) (f (plus m j)))) 0 n
  have d : SeqDef M P := by
    intro Γ A i j a b
    let r := (Num.const m).add a
    exact hitD (entryD (V.const _) (r.cp ((FnV.fixed h).call r))) (Num.const _) (Num.const _) b
  apply geom_cover (size_card (gapR U W n n) n) (slice_local (gapR _ _ _ _) _) d
    (fun _ _ => hit_level) (fun i => ?_) (fun w e => ?_)
  · rw [sp,ps]; exact s _ _ _
  obtain ⟨x,rfl,t,y⟩ := e
  obtain ⟨i,a,b⟩ := (v n x).mp t
  rcases split_lt i m with l|l
  · exact (y ((p n x).mpr ⟨i,a,by rwa [lo_tab],by rwa [look_tab h l]⟩)).elim
  obtain ⟨j,rfl⟩ := apart l
  exact ⟨j,x,rfl,b⟩

theorem blend_cap (s : Summable M H) (h : Inside f) (v : Blend M H f U) :
    Cap U 1 1 := by
  intro n
  let P := fun j => Hit (entry M H (cp j (f j))) 0 n
  have d : SeqDef M P := fun a b => hitD
    (entryD (V.const _) (a.cp ((FnV.fixed h).call a))) (Num.const _) (Num.const _) b
  apply geom_cover (hit_count _ _ _) (hit_pred _ _ _) d (fun _ _ => hit_level)
  · intro i; rw [show (1:N M)=S 0 from rfl,sp,zp]; exact s _ _ _
  rintro _ ⟨x,rfl,t⟩
  obtain ⟨i,_,b⟩ := (v _ _).mp t
  exact ⟨i,x,rfl,b⟩

theorem blendApprox (s : Summable M H) (h : Inside f) (v : Blend M H f U)
    {m z k a : N M} (p : Partial M H (tab m f) W) (c : Cap W m z)
    (t : stretch (S z) k ≤ stretch a m) : Cap U k a := by
  intro n
  have e : charge U 0 n = plus (charge W 0 n) (size (Gap U W n n) n) := by
    apply size_add (T:=stage U 0 n) (stageR _ _ _) (gapR _ _ _ _) (stageL _ _ _)
      (fun _ x y => y.2 x)
    intro x
    exact ⟨fun a => if b : stage W 0 n x then .inl b else .inr ⟨a,b⟩,
      fun a => a.elim (partial_sub h v p n x) And.left⟩
  have r : stretch (charge U 0 n) m ≤ stretch (S z) n := by
    rw [e,stretch_add,show S z = plus z 1 from by rw [show (1:N M)=S 0 from rfl,ps,p0],
      stretch_add]
    have b := blend_tail s h v m n p
    rw [stretch_s] at b
    exact sum_mono (c _) (ll (leP _ _) b)
  apply cancel_stretch (n:=m)
  rw [stretch_swap,stretch_swap a]
  apply ll (stretch_mono k r)
  rw [stretch_swap]
  exact stretch_mono n t

def Ticket (M : Model.{u}) (G : M.obj) (k v r t : N M) :=
  Reaches (entry M G r) 0 k (lo v) (lo (hi v)) ∧
  Cap (entry M G t) (lo (hi (hi v))) (hi (hi (hi v))) ∧
  stretch (S (hi (hi (hi v)))) k ≤ stretch (S (lo v)) (lo (hi (hi v)))

def attempt (M : Model.{u}) (G : M.obj) (f : Fn M) (k v : N M) :=
  Ticket M G k v (tab (lo (hi v)) f) (tab (lo (hi (hi v))) f)

theorem charge_eq (h : Inside f) (v : Blend M H f U) (m : N M)
    (p : Partial M H (tab m f) W) : charge W 0 m = charge U 0 m := by
  have e : stage W 0 m = stage U 0 m := funext fun x => propext (partial_exact h v m p x)
  exact congrArg (fun P => size P m) e

theorem ticket_sound {G : M.obj} (s : Summable M H) (h : Inside f) (v : Blend M H f U)
    (p : ∀ w, Partial M H w (entry M G w)) {k a : N M} (t : attempt M G f k a) :
    Digit U k (lo a) := by
  obtain ⟨d,e,r⟩ := t
  unfold Reaches at d
  rw [charge_eq h v _ (p _)] at d
  exact ⟨⟨_,d⟩,blendApprox s h v (p _) e r⟩

theorem ticket_exists {G : M.obj} (h : Inside f) (v : Blend M H f U)
    (p : ∀ w, Partial M H w (entry M G w))
    (r : ¬∃ k a, FloorAt U k a ∧ Cap U k a) (k : N M) : ∃ a, attempt M G f k a := by
  let a := digit U k
  obtain ⟨⟨n,u⟩,c⟩ := digit_spec U k
  have y : ¬FloorAt U k (S a) := fun t => r ⟨k,_,t,c⟩
  obtain ⟨m,o⟩ := not_forall.mp y
  obtain ⟨z,d⟩ := not_forall.mp o
  have i : Cap U m z := byContradiction fun b => d fun t => (b t).elim
  have j := (total _ _).resolve_left (fun b => d fun _ => b)
  have e : stretch (S (stretch z k)) k ≤ stretch (S a) (plus m k) := by
    rw [stretch_assoc]; exact stretch_mono k (Sle.mpr j)
  have r' : Cap U (plus m k) (stretch z k) := by
    intro l; rw [stretch_assoc,stretch_swap z]; exact stretch_mono k (i l)
  refine ⟨cp a (cp n (cp (plus m k) (stretch z k))),?_⟩
  simp only [attempt,Ticket,lo_cp,hi_cp,Reaches,charge_eq h v _ (p _)]
  refine ⟨u,cap_mono ?_ r',e⟩
  intro x b
  obtain ⟨l,t⟩ := (covered _ _ _).mp b
  exact stage_open _ (partial_sub h v (p _) l x t)

end IU8113

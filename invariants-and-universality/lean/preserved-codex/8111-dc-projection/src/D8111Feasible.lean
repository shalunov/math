import D8111Limit

/-! The actual tree over each play, with its exact internally
countable set of branches. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable {r : Real M} {p q : Plays M} {f : Fn M} {w v : N M}
def Begins (w : N M) (f : Fn M) := ∀ i, i < lo w → look w i = f i
theorem beginsD (n : Num A i) (u : FnV A t) : D A (fun z => Begins (i z) (t z)) := by
  apply D.allN
  let m := Num.norm (V.last A)
  exact (m.lt n.up.lo).imp ((n.up.look m).eq (u.up.call m))
theorem own_tab (u : Inside f) (n) : Begins (tab n f) f :=
  fun _ e => look_tab u (by rwa [lo_tab] at e)
theorem Begins.pre (b : Begins w f) (c : Pre v w) : Begins v f :=
  fun i e => (c.2 i e).trans (b i (tll e c.1))
theorem pre_of_begins (b : Begins w f) (c : Begins v f) (d : lo w ≤ lo v) :
    Pre w v := ⟨d,fun i t => (b i t).trans (c i (tll t d)).symm⟩

def Feasible (r : Real M) (z : M.obj) (w : N M) :=
  ∃ y g : M.obj, (playBasis M).norm y = y ∧ Addressed r y (val M g) ∧
    (playBasis M).front z (lo w) = (playBasis M).front y (lo w) ∧ Begins w (val M g)
theorem feasibleD (d : RV A x) (u : V A a) (n : Num A i) :
    D A (fun z => Feasible (x z) (a z) (i z)) := by
  apply D.ex; apply D.ex
  let y := (V.last A).up
  let g := FnV.rd (V.last A.up)
  exact (((playBasis M).normD y).eq y).and ((addressedD d.up.up y g).and
    ((((playBasis M).frontD u.up.up n.up.up.lo).eq
      ((playBasis M).frontD y n.up.up.lo)).and (beginsD n.up.up g)))

def addr (p : Plays M) := (plays M).addr p
theorem feasible_iff (r : Real M) (p : Plays M) (w : N M) :
    Feasible r (addr p) w ↔ ∃ q : Plays M, ∃ g : Fn M, Inside g ∧ ClosedSet r q g ∧
      (plays M).near p q (lo w) ∧ Begins w g := by
  constructor
  · rintro ⟨y,G,t,h,e,b⟩
    obtain ⟨q,u⟩ := (playBasis M).range y
    rw [t] at u
    subst y
    exact ⟨q,_,fnVal M G,h,((playBasis M).near _ _ _).mpr e,b⟩
  rintro ⟨q,g,v,h,t,b⟩
  refine ⟨_,graphOf g,(playBasis M).fix q,?_⟩
  rw [v.graph.fun_eq]
  exact ⟨h,((playBasis M).near _ _ _).mp t,b⟩

theorem feasible_open (r : Real M) (w : N M) :
    (plays M).IsOpen (fun p => Feasible r (addr p) w) := by
  rintro p ⟨z,g,b,e,d,u⟩
  exact ⟨lo w,fun q t => ⟨z,g,b,e,(((playBasis M).near _ _ _).mp t).symm.trans d,u⟩⟩
theorem feasible_down (h : Feasible r (addr p) w) (d : Pre v w) :
    Feasible r (addr p) v := by
  obtain ⟨q,g,a,b,t,u⟩ := (feasible_iff _ _ _).mp h
  exact (feasible_iff _ _ _).mpr ⟨q,g,a,b,
    ⟨fun j x => t.1 j (tll x d.1),fun j x => t.2 j (tll x d.1)⟩,u.pre d⟩

def Branch (r : Real M) (z : M.obj) (f : Fn M) :=
  ∀ n, Feasible r z (tab n f)
theorem branchD (d : RV A x) (u : V A a) (v : FnV A t) :
    D A (fun z => Branch (x z) (a z) (t z)) := by
  apply D.allN
  exact feasibleD d.up u.up ((Num.norm (V.last A)).tab v.up)
theorem branch_iff (u : Inside f) : Branch r (addr p) f ↔ ClosedSet r p f := by
  constructor
  · intro d
    apply is_closed u
    intro n
    obtain ⟨q,g,v,h,a,t⟩ := (feasible_iff r p _).mp (d n)
    rw [lo_tab] at a
    exact ⟨q,g,v,h,a,fun i b => (look_tab u b).symm.trans (t i (by rwa [lo_tab]))⟩
  exact fun t n => (feasible_iff _ _ _).mpr
    ⟨p,f,u,t,((playBasis M).near _ _ _).mpr rfl,own_tab u n⟩

def Index (J : M.obj) (f : Fn M) := asN M (read M J (realOf f).v)
theorem indexD (h : V A a) (u : FnV A t) : Num A (fun z => Index (a z) (t z)) :=
  Num.norm (h.rd (realD u).v)
def Thin (r : Real M) := ∀ p : Plays M, ∃ J : M.obj, ∀ f g : Fn M, Inside f → Inside g →
    Branch r (addr p) f → Branch r (addr p) g → Index J f = Index J g → f = g

def Projection (r : Real M) (p : Plays M) :=
  ∃ f : Fn M, Inside f ∧ Branch r (addr p) f

theorem exact_tree (dc : DC M) (F : M.obj) (b : BorelIncidence M F) (s : Sections M F) :
    ∃ r : Real M, Well r ∧ Thin r ∧ ∀ p, Escape M F p ↔ Projection r p := by
  obtain ⟨r,h,d⟩ := extract (tripleBasis M) dc (witnesses_borel F b)
  refine ⟨r,h,?_,?_⟩
  · intro p
    obtain ⟨J,t⟩ := witnesses_countable F s p
    refine ⟨J,fun f g u v a c e => ?_⟩
    have m := (branch_iff u).mp a
    have n := (branch_iff v).mp c
    exact closed_injective h u v m n (t (realOf f) (realOf g)
      ((d (p,_)).mpr (closed_sound h u m).1) ((d (p,_)).mpr (closed_sound h v n).1) e)
  intro p
  constructor
  · rintro ⟨y,t⟩
    have v := encode_in r p y
    exact ⟨_,v,(branch_iff v).mpr (closed_complete h ((d (p,y)).mp t))⟩
  rintro ⟨f,u,t⟩
  exact ⟨realOf f,(d (p,_)).mpr (closed_sound h u ((branch_iff u).mp t)).1⟩

end IU8111DC

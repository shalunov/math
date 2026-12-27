import IU883Carrier
open IU16410 IU823FO IU622F IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU883
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

theorem patch (w : N M) (x : Real M) : ∃ y, Cylinder w y ∧ E0 y x := by
  let f := fun i => if i < lo w then look w i else bit x i
  have h : Inside f := graph_exists (by
    unfold f
    apply Num.cond
    · fo
    · fw
    · exact (RV.const x).bit.call (Num.norm (V.root M)))
  refine ⟨tape f,fun i l => ?_,lo w,fun i l => ?_⟩
  · rw [h.bit_tape]; unfold f; rw [ite_eq_left l]
  · rw [h.bit_tape]; unfold f; rw [ite_eq_right (nlt l),bit_bool]

/-- On two inequivalent tails an arbitrary internal event has a repeated
truth value after transposition and finite changes. The event may carry
any parameters of the model. No Borel or measure hypothesis occurs. -/
theorem repeat_value (ad : AD M) {P : Real M → Real M → Prop} (d : Relation P) :
    ∃ x y u v : Real M, ¬ E0 x y ∧ E0 u y ∧ E0 v x ∧ (P x y ↔ P u v) := by
  obtain ⟨a,w,p,g,r⟩ := dichotomy ad d
  let s := IU882.blank M
  obtain ⟨t,ne⟩ := escape s
  have l : ¬ E0 s t := fun e => ne e.symm.le
  obtain ⟨x,c,hx⟩ := patch (look w 0) (embed a s)
  obtain ⟨y,b,hy⟩ := patch (look w 1) (embed a t)
  obtain ⟨u,f,hu⟩ := patch (look w 0) (embed a t)
  obtain ⟨v,h,hv⟩ := patch (look w 1) (embed a s)
  have k := r x y c b (full_hit g l hx hy)
  have j := r u v f h (full_hit g (fun e => l e.symm) hu hv)
  exact ⟨x,y,u,v,fun e => l (reflect g (hx.symm.trans (e.trans hy))),
    hu.trans hy.symm,hv.trans hx.symm,k.trans j.symm⟩

theorem finite_degree {x y : Real M} (h : E0 x y) : degree x = degree y :=
  (degree_eq _ _).mpr ⟨h.le,h.symm.le⟩

theorem degree_repeat (ad : AD M) {G L R : M.obj} {c b : Real M}
    (h : Carrier M G L R c b) {P : Real M → Real M → Prop} (d : Relation P) :
    ∃ x y u v : Real M, degree x ≠ degree y ∧ E0 u y ∧ E0 v x ∧ (P x y ↔ P u v) := by
  obtain ⟨x,y,u,v,k,r,s,e⟩ := repeat_value ad
    (P:=fun x y => P (actOn G x) (actOn G y)) (fun i j => d (act_v G i) (act_v G j))
  obtain ⟨_,_,_,red,_,_,_,_,t,_⟩ := h
  exact ⟨_,_,_,_,fun a => k ((red _ _).mpr a),t _ _ r,t _ _ s,e⟩

/-- Every internal relation on pairs, including ones not given by a code
for a Borel set. Its membership assertion is evaluated directly in M. -/
def AllEvents (M : Model.{u}) :=
  ∀ A : M.obj, ∃ x y u v : Real M,
    degree x ≠ degree y ∧ E0 u y ∧ E0 v x ∧
    (M.atPair A x.v y.v ↔ M.atPair A u.v v.v)

theorem all_events (ad : AD M) {G L R : M.obj} {c b : Real M}
    (h : Carrier M G L R c b) : AllEvents M := by
  intro A
  exact degree_repeat ad h (P:=fun x y => M.atPair A x.v y.v)
    (fun i j => (i.v.ord j.v).mem (V.const _))

/-- Any internally given value rule that is invariant under transposition
with arbitrary finite changes misses both degrees on some admissible pair. -/
theorem miss {F : Real M → Real M → M.obj}
    (ad : AD M) {G L R : M.obj} {c b : Real M} (h : Carrier M G L R c b)
    (d : ∀ {Δ : Type u} {B : Ctx M Δ} {x y : Δ → Real M},
      RV B x → RV B y → V B (fun t => F (x t) (y t)))
    (eq : ∀ x y u v, degree x ≠ degree y → E0 u y → E0 v x → F x y = F u v) :
    ∃ x y, degree x ≠ degree y ∧ F x y ≠ degree x ∧ F x y ≠ degree y := by
  obtain ⟨x,y,u,v,ne,p,q,e⟩ := degree_repeat ad h
    (P:=fun x y => F x y = degree x) (fun i j => (d i j).eq (V.degree i))
  rw [← eq _ _ _ _ ne p q,finite_degree p] at e
  exact ⟨x,y,ne,fun a => ne (a.symm.trans (e.mp a)),fun a => ne ((e.mpr a).symm.trans a)⟩

def value (F : M.obj) (x y : Real M) := read M F (M.ordered x.v y.v)

def PairObstruction (M : Model.{u}) :=
  ∀ F : M.obj,
    (∀ x y u v : Real M, degree x ≠ degree y → E0 u y → E0 v x →
      value F x y = value F u v) →
    ∃ x y : Real M, degree x ≠ degree y ∧ value F x y ≠ degree x ∧ value F x y ≠ degree y

theorem pair_obstruction (ad : AD M) {G L R : M.obj} {c b : Real M}
    (h : Carrier M G L R c b) : PairObstruction M :=
  fun F => miss (F:=value F) ad h (fun i j => (V.const _).rd (i.v.ord j.v))


/-- The argument of the proposed choice function is a real in the
particular compact range. T is evaluated only on degree-distinct pairs. -/
def testPoint (G T : M.obj) (x y : Real M) :=
  actOn G (view M (value T x y))

def AtCarrier (M : Model.{u}) (G R : M.obj) :=
  ∀ T S : M.obj,
    (∀ x y u v : Real M, degree x ≠ degree y → E0 u y → E0 v x →
      E0 (view M (value T x y)) (view M (value T u v))) →
    (∀ w z : Real M, degree w = degree z → read M S w.v = read M S z.v) →
    ∃ x y : Real M, degree x ≠ degree y ∧ M.mem (testPoint G T x y).v R ∧
      read M S (testPoint G T x y).v ≠ degree x ∧ read M S (testPoint G T x y).v ≠ degree y

theorem at_carrier (ad : AD M) {G L R : M.obj} {c b : Real M}
    (h : Carrier M G L R c b) : AtCarrier M G R := by
  intro T S edit invariant
  have m := h.1.1
  have red := h.2.2.2.1
  have im := h.2.2.2.2.2.1
  obtain ⟨x,y,ne,f,g⟩ := miss (F:=fun x y => read M S (testPoint G T x y).v) ad h
    (fun i j => (V.const _).rd (act_v G (RV.view ((V.const T).rd (i.v.ord j.v)))).v)
    (fun x y u v k p q => invariant _ _ ((red _ _).mp (edit _ _ _ _ k p q)))
  refine ⟨x,y,ne,(im _).mpr ⟨view M (value T x y),?_⟩,f,g⟩
  obtain ⟨z,e⟩ := (C_spec _).mp (m.2 _ (real_mem (view M (value T x y))))
  unfold testPoint actOn
  rw [e,view_eq]

/-- Full internal obstruction and compact carrier ingredients for 8.8.3.
This does not construct the label graphs or their Borel codes. -/
theorem internal_obstruction_and_carrier_8_8_3 (M : Model.{u}) (ad : AD M) :
    ∃ G L R c b, Carrier M G L R c b ∧ AllEvents M ∧ PairObstruction M ∧ AtCarrier M G R := by
  obtain ⟨G,L,R,c,b,h⟩ := compact_carrier M ad
  exact ⟨G,L,R,c,b,h,all_events ad h,pair_obstruction ad h,at_carrier ad h⟩

end IU883

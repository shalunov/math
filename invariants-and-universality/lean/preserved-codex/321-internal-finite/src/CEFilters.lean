import CEAnswers
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {X : Form M} {r t w : M.obj}

theorem least (s : Small M a) (h : M.mem b a)
    (inf : ∀ x y, M.mem x a → M.mem y a → M.mem (cap M x y) a) :
    ∃ z, M.mem z a ∧ ∀ x, M.mem x a → M.sub z x := by
  apply inductionSet (p:=fun v => ∃ z, M.mem z a ∧ ∀ x, M.mem x v → M.sub z x) _ s _ _
  · ob
  · exact ⟨b,h,fun x hx => (M.empty_spec x hx).elim⟩
  intro v x _ hx ih
  obtain ⟨y,hy,m⟩ := ih
  refine ⟨_,inf y x hy hx,fun w hw => ?_⟩
  rcases (mem_add _ _ _).mp hw with k|rfl
  · exact subtrans (cap_sub _ _) (m w k)
  · rw [cap_symm]; exact cap_sub _ _

def above (M : Model.{u}) (a r b x : M.obj) :=
  M.atPair (qmeet M a r) (M.ordered (fiber M a r b) (fiber M a r x)) (fiber M a r b)

theorem Kernel.above (p : Kernel X r) (hb : M.mem b X.car) (hx : M.mem x X.car) :
    CE321.above M X.car r b x ↔ M.atPair r b (cap M b x) :=
  (qmeet_at p hb hx).trans (p.same hb)
theorem cap_assoc (a b c : M.obj) :
    cap M (cap M a b) c = cap M a (cap M b c) :=
  M.ext _ _ fun t => by simp only [mem_cap,and_assoc]

theorem Kernel.principal (p : Kernel X r) (hb : M.mem b X.car) :
    ∃ d, M.mem d X.car ∧ ∀ x, M.mem x X.car →
      (CE321.above M X.car r b x ↔ M.sub d x) := by
  obtain ⟨F,e⟩ := sep X.car (p:=fun x => M.atPair r b (cap M b x)) (by ob)
  have fs := X.small.down (b:=F) (fun _ h => ((e _).mp h).1)
  have bF : M.mem b F := (e _).mpr ⟨hb,by rw [cap_eq (subrefl _)]; exact p.refl _ hb⟩
  have close (x y) (hx : M.mem x F) (hy : M.mem y F) : M.mem (cap M x y) F := by
    obtain ⟨l,u⟩ := (e x).mp hx
    obtain ⟨k,v⟩ := (e y).mp hy
    apply (e _).mpr
    refine ⟨X.inf l k,?_⟩
    rw [← cap_assoc]
    exact p.trans v (p.inf u (p.refl y k))
  obtain ⟨d,hd,t⟩ := least fs bF close
  obtain ⟨hd',u⟩ := (e d).mp hd
  refine ⟨d,hd',fun x hx => (p.above hb hx).trans ⟨fun h => t x ((e x).mpr ⟨hx,h⟩),?_⟩⟩
  intro l
  have v := p.inf u (p.refl x hx)
  rw [cap_assoc,cap_eq l] at v
  exact p.trans u (p.sym v)

theorem Kernel.intersections (p : Kernel X r) (hw : Presents X w) (hb : M.mem b X.car) :
    ∃ d, M.mem d X.car ∧ ∀ z : Real M,
      (CE321.above M X.car r b (col M X.n.v w z.v) ↔
        ∀ i, M.mem i d → M.mem z.v (read M w i)) := by
  obtain ⟨d,hd,h⟩ := p.principal hb
  refine ⟨d,hd,fun z => ?_⟩
  rw [h _ (hw.2 ▸ (in_shape _ _).2.2.2 _ z.sub)]
  exact ⟨fun u i hi => ((mem_col _ _ _ _).mp (u i hi)).2,
    fun u i hi => (mem_col _ _ _ _).mpr ⟨(M.power_spec _ _).mp (X.bounds d hd) i hi,u i hi⟩⟩

theorem Kernel.separate (p : Kernel X r) (hx : M.mem x X.car) (hy : M.mem y X.car) :
    fiber M X.car r x = fiber M X.car r y ↔
    ∀ b, M.mem b X.car → (CE321.above M X.car r b x ↔ CE321.above M X.car r b y) := by
  constructor
  · intro e b _; unfold CE321.above; rw [e]
  intro h
  have u := h x hx
  have v := h y hy
  rw [p.above hx hx,p.above hx hy,cap_eq (subrefl x)] at u
  rw [p.above hy hx,p.above hy hy,cap_eq (subrefl y),cap_symm] at v
  exact (p.same hx).mpr (p.trans (u.mp (p.refl x hx)) (p.sym (v.mpr (p.refl y hy))))

/-- A rule of arity n is completely recorded by the accepted joint shapes.
The code space itself is a finite set of M. -/
def ruleSpace (M : Model.{u}) (n : M.obj) :=
  M.power (M.power (prod M (M.power n) (M.power n)))
theorem rules_finite (n : N M) : Small M (ruleSpace M n.v) :=
  ((nsmall n).power.product (nsmall n).power).power.power
def ruleCode (M : Model.{u}) (n e f : M.obj) :=
  cut M (M.power (prod M (M.power n) (M.power n))) fun t =>
    ∃ w v, Tuple M n w ∧ Tuple M n v ∧ joint M n n w v = t ∧ agrees M e f f n n w v

theorem rules_exact (n : N M) (e f : M.obj) (u : Uniform M e f f n.v n.v) :
    M.mem (ruleCode M n.v e f) (ruleSpace M n.v) ∧
    ∀ w v, Tuple M n.v w → Tuple M n.v v →
      (agrees M e f f n.v n.v w v ↔ M.mem (joint M n.v n.v w v) (ruleCode M n.v e f)) := by
  have d : D (base M) (fun t =>
      ∃ w v, Tuple M n.v w ∧ Tuple M n.v v ∧ joint M n.v n.v w v = t ∧
       agrees M e f f n.v n.v w v) := by
    unfold agrees; repeat' first | shstep | with_reducible apply djoint | with_reducible apply dans
  refine ⟨(M.power_spec _ _).mpr (fun _ h => ((mem_cut _ d _).mp h).1),?_⟩
  intro w v hw hv
  rw [ruleCode,mem_cut _ d]
  constructor
  · intro h; refine ⟨(M.power_spec _ _).mpr ?_,w,v,hw,hv,rfl,h⟩
    have p := joint_link n n w v
    apply p.mono
    intro x y k
    obtain ⟨l,t⟩ := p.at k
    exact (at_prod _ _ _ _).mpr ⟨(actual n w).bounds _ l,(actual n v).bounds _ t⟩
  · rintro ⟨_,a,b,ha,hb,k,h⟩; exact (u _ _ _ _ ha hb hw hv k).mp h
end CE321

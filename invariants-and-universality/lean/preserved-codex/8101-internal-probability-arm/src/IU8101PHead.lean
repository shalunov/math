import IU8101PMeasurable
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R μ ν E Z W G U r : M.obj} {h : N M}

def QuotientSmall (M : Model.{u}) (X Dm E ν W : M.obj) :=
  M.sub W (Q M X E M.omega) ∧
  ∃ n : N M, ∃ U, M.sub U (Q M X E (initial M n.v)) ∧
    Event (piChart M X Dm (initial M n.v)) (pullQ M X E (initial M n.v) U) ∧
    read M ν (cylinder M X (initial M n.v) (pullQ M X E (initial M n.v) U)) = M.empty ∧
    ∀ t, M.mem t (Q M X E M.omega) → (M.mem t W ↔ M.mem (rest M (initial M n.v) t) U)

def QuotientRoster (M : Model.{u}) (X Dm E ν G : M.obj) :=
  On M M.omega G ∧ ∀ i : N M, QuotientSmall M X Dm E ν (read M G i.v)

def QuotientCovers (M : Model.{u}) (X Dm E ν Z : M.obj) :=
  ∃ G, QuotientRoster M X Dm E ν G ∧ ∀ t, M.mem t Z → ∃ i : N M, M.mem t (read M G i.v)

def QuotientHead (M : Model.{u}) (X Dm E ν Z : M.obj) (h : N M) :=
  ∃ U G, M.sub U (Q M X E (initial M h.v)) ∧
    Event (piChart M X Dm (initial M h.v)) (pullQ M X E (initial M h.v) U) ∧
    QuotientRoster M X Dm E ν G ∧ ∀ t, M.mem t (Q M X E M.omega) → avoid M G t →
      (M.mem t Z ↔ M.mem (rest M (initial M h.v) t) U)

def NullDetection (M : Model.{u}) (X Dm E ν : M.obj) :=
  ∀ Z, M.sub Z (Q M X E M.omega) →
    CompletedEvent (piChart M X Dm M.omega) ν (pullQ M X E M.omega Z) M.empty →
    QuotientCovers M X Dm E ν Z

theorem quotient_cylinder (X E U : M.obj) (n : N M) {x : M.obj} (hx : M.mem x (Part M X M.omega)) :
    M.mem x (cylinder M X (initial M n.v) (pullQ M X E (initial M n.v) U)) ↔
      M.mem (rest M (initial M n.v) (q M X E M.omega x)) U := by
  rw [cylinder,back_spec (rest_internal _ _),pullQ_spec,and_iff_right hx,
    and_iff_right (rest_mem (prefix_sub n) hx),q_rest (prefix_sub n)]

theorem roster_descend (ad : AD M) (c : CBER M X Dm C R E) (g : Roster M X Dm E ν G) :
    ∃ H, QuotientRoster M X Dm E ν H ∧ ∀ x, M.mem x (Part M X M.omega) → ∀ i : N M,
      M.mem (q M X E M.omega x) (read M H i.v) ↔ M.mem x (read M G i.v) := by
  let F := fun i => Chart.part M (Q M X E M.omega) fun t =>
    ∃ x, M.mem x (read M G i) ∧ q M X E M.omega x = t
  have v : V (base M) F := by
    apply vPart (V.const _)
    apply D.ex
    exact ((V.last _).mem ((V.const G).rd (V.root M).up.up.up)).and
      ((q_internal _ _ _ (V.last _)).eq (V.last _).up)
  let H := tab M M.omega F
  have j (i : N M) (t : M.obj) : M.mem t (read M H i.v) ↔ M.mem t (Q M X E M.omega) ∧
      ∃ x, M.mem x (read M G i.v) ∧ q M X E M.omega x = t := by
    unfold H
    rw [(tab_spec _ v).2 _ i.ok]
    exact Chart.part_spec (D.ex (((V.last _).mem (V.const _)).and
      ((q_internal _ _ _ (V.last _)).eq (V.root M).up))) _
  have l (x) (hx : M.mem x (Part M X M.omega)) (i : N M) :
      M.mem (q M X E M.omega x) (read M H i.v) ↔ M.mem x (read M G i.v) := by
    rw [j]
    refine ⟨fun a => ?_,fun b => ⟨q_mem hx,x,b,rfl⟩⟩
    obtain ⟨y,hy,e⟩ := a.2
    have b := (g.2 i).2.1.1 _ hy
    obtain ⟨n,U,_,_,d⟩ := (g.2 i).1
    rw [d,quotient_cylinder _ _ _ _ b,e] at hy
    rwa [d,quotient_cylinder _ _ _ _ hx]
  refine ⟨H,⟨(tab_spec M.omega v).1,fun i => ?_⟩,l⟩
  obtain ⟨n,U,u,d,e⟩ := (g.2 i).1
  refine ⟨fun _ h => ((j _ _).mp h).1,n,U,u,d,by rw [←e]; exact (g.2 i).2.2,fun t ht => ?_⟩
  obtain ⟨x,hx,rfl⟩ := q_onto ad c.family c.codes.presented (fun _ b => b) _ ht
  rw [l _ hx,e,quotient_cylinder _ _ _ _ hx]

theorem measured_representation (ad : AD M) (c : CBER M X Dm C R E) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (erg : EventuallyErgodic M X Dm E μ h)
    (v : CompletedEvent (piChart M X Dm M.omega) ν (pullQ M X E M.omega Z) r) :
    HeadRepresentation M X Dm E ν (pullQ M X E M.omega Z) h := by
  apply head_completed ad c s m erg _ v
  intro x y hx hy t
  rw [pullQ_spec,pullQ_spec,and_iff_right hx,and_iff_right hy,t]

theorem probability_head (ad : AD M) (c : CBER M X Dm C R E) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (erg : EventuallyErgodic M X Dm E μ h)
    (Z : M.obj) (_z : M.sub Z (Q M X E M.omega)) {r : M.obj}
    (v : CompletedEvent (piChart M X Dm M.omega) ν (pullQ M X E M.omega Z) r) :
    QuotientHead M X Dm E ν Z h := by
  obtain ⟨U,L,w,d,g,f⟩ := measured_representation ad c s m erg v
  obtain ⟨G,t,y⟩ := roster_descend ad c g
  refine ⟨U,G,w,d,t,fun z hz a => ?_⟩
  obtain ⟨x,hx,rfl⟩ := q_onto ad c.family c.codes.presented (fun _ b => b) _ hz
  have u := f x hx (fun i b => a i ((y x hx i).mpr b))
  rwa [pullQ_spec,and_iff_right hx] at u

theorem probability_detection_forward (ad : AD M) (c : CBER M X Dm C R E) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (erg : EventuallyErgodic M X Dm E μ h) :
    NullDetection M X Dm E ν := by
  intro Z z v
  obtain ⟨L,g,f⟩ := cover_null ad c.codes s m v (measured_representation ad c s m erg v)
  obtain ⟨G,t,y⟩ := roster_descend ad c g
  refine ⟨G,t,fun u hu => ?_⟩
  obtain ⟨x,hx,rfl⟩ := q_onto ad c.family c.codes.presented (fun _ b => b) _ (z _ hu)
  obtain ⟨i,d⟩ := f x ((pullQ_spec _ _ _ _ _).mpr ⟨hx,hu⟩)
  exact ⟨i,(y x hx i).mpr d⟩

end IU8101.FO.Probability

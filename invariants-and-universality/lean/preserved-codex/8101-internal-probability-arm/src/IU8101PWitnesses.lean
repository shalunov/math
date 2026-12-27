import IU8101PObstacles
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R E μ ν W O Z L B : M.obj} {h : N M}

def Witnesses (M : Model.{u}) (X Dm ν Z L O : M.obj) :=
  On M M.omega L ∧ On M M.omega O ∧
  (∀ i : N M, Delta M X Dm (read M L i.v) (read M O i.v) ∧ M.sub (read M L i.v) Z) ∧
  ∃ B, Event (piChart M X Dm M.omega) B ∧ read M ν B = M.empty ∧
    ∀ x, M.mem x Z → ¬ M.mem x B → ∃ i : N M, M.mem x (read M L i.v)

def goodClass (M : Model.{u}) (X E ν W : M.obj) (h : N M) :=
  Chart.part M (Part M X (initial M h.v)) (Sat M X E (initial M h.v) (good M X (initial M h.v) ν W))

theorem goodClass_spec (X E ν W : M.obj) (h : N M) (z : M.obj) :
    M.mem z (goodClass M X E ν W h) ↔ M.mem z (Part M X (initial M h.v)) ∧
      Sat M X E (initial M h.v) (good M X (initial M h.v) ν W) z :=
  Chart.part_spec (satD _ _ _ _) _

theorem goodClass_event (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (w : Event (piChart M X Dm M.omega) W) (h : N M) :
    Event (piChart M X Dm (initial M h.v)) (goodClass M X E ν W h) := by
  have v := (good_event ad c.codes s m (prefix_sub h) w).1
  have a : M.sub (initial M h.v) (initial M h.v) := fun _ t => t
  obtain ⟨U,u,b,d⟩ := finite_saturation ad c a ((bounded_chart c.codes a _).mpr v.2)
  have eq : goodClass M X E ν W h = U := by
    apply M.ext
    intro x
    rw [goodClass_spec]
    exact ⟨fun l => (d x l.1).mpr l.2,fun l => ⟨u x l,(d x (u x l)).mp l⟩⟩
  rw [eq]
  exact ⟨u,(bounded_chart c.codes a _).mp b⟩

theorem vGoodClass (X E ν : M.obj) (h : N M) {W : Γ → M.obj} (w : V A W) :
    V A (fun z => goodClass M X E ν (W z) h) := by
  apply vPart (V.const _)
  apply D.ex
  have y := V.last A.up.up
  exact (y.mem (V.const _)).and (((q_internal X E (initial M h.v) (V.last A.up).up).eq
    (q_internal _ _ _ y)).and (y.mem (vGood X ν (V.const _) w.up.up.up)))

def hit (M : Model.{u}) (X E ν L : M.obj) (h : N M) :=
  Chart.part M (Part M X (initial M h.v)) fun x =>
    ∃ i : N M, M.mem x (goodClass M X E ν (read M L i.v) h)

theorem hit_spec (X E ν L : M.obj) (h : N M) (x : M.obj) :
    M.mem x (hit M X E ν L h) ↔ ∃ i : N M, M.mem x (goodClass M X E ν (read M L i.v) h) := by
  apply Iff.trans (Chart.part_spec (D.exN ((V.root M).up.mem
    (vGoodClass X E ν h ((V.const L).rd (Num.norm (V.last (base M))).v)))) x)
  refine ⟨And.right,fun k => ⟨?_,k⟩⟩
  obtain ⟨_,b⟩ := k
  exact ((goodClass_spec _ _ _ _ _ _).mp b).1

theorem hit_event (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (w : Witnesses M X Dm ν Z L O) (h : N M) :
    Event (piChart M X Dm (initial M h.v)) (hit M X E ν L h) ∧
    BlockInvariant M X E (initial M h.v) (hit M X E ν L h) := by
  constructor
  · let G := tab M M.omega fun i => goodClass M X E ν (read M L i) h
    have r (i : N M) : read M G i.v = goodClass M X E ν (read M L i.v) h :=
      (tab_spec _ (vGoodClass X E ν h ((V.const L).rd (V.root M)))).2 _ i.ok
    have g (i : N M) : Event (piChart M X Dm (initial M h.v)) (read M G i.v) := by
      rw [r];exact goodClass_event ad c s m (w.2.2.1 i).1.1 h
    obtain ⟨U,u,j⟩ := event_join g
    have e : hit M X E ν L h = U := by
      apply M.ext
      intro x
      rw [hit_spec,j]
      simp only [r]
    rwa [e]
  intro x y hx hy q
  rw [hit_spec,hit_spec]
  exact exists_congr fun _ => by rw [goodClass_spec,goodClass_spec,and_iff_right hx,and_iff_right hy,Sat,Sat,q]

def barrier (M : Model.{u}) (X Dm E ν L O : M.obj) (h k : N M) :=
  obstacle M X Dm E ν (read M L (lo k).v) (read M O (lo k).v) h (lo (hi k)) (hi (hi k))

theorem barrierV (X Dm E ν L O : M.obj) (h : N M) {k : Γ → N M} (v : Num A k) :
    V A (fun z => barrier M X Dm E ν L O h (k z)) :=
  vObstacle X Dm E ν h ((V.const L).rd v.lo.v) ((V.const O).rd v.lo.v) v.hi.lo v.hi.hi

theorem barrier_small (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (erg : EventuallyErgodic M X Dm E μ h) (w : Witnesses M X Dm ν Z L O) (k : N M) :
    FixedSmall M X Dm E ν h (barrier M X Dm E ν L O h k) :=
  obstacle_small ad c s m erg (w.2.2.1 _).1 _ _

theorem hit_recovers (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (w : Witnesses M X Dm ν Z L O) (z : BlockInvariant M X E M.omega Z)
    {x : M.obj} (b : M.mem x (Part M X M.omega))
    (y : M.mem (rest M (initial M h.v) x) (hit M X E ν L h))
    (pass : ∀ k : N M, ¬ M.mem x (barrier M X Dm E ν L O h k)) : M.mem x Z := by
  obtain ⟨i,r⟩ := (hit_spec _ _ _ _ _ _).mp y
  obtain ⟨_,t,_,eq,u⟩ := (goodClass_spec _ _ _ _ _ _).mp r
  rw [q_rest (prefix_sub h)] at eq
  have p : Passing M X Dm E ν (read M L i.v) (read M O i.v) (q M X E M.omega x) h := by
    intro n j l d
    by_contra k
    apply pass (cp i (cp n j))
    rw [barrier,lo_cp,hi_cp,lo_cp,hi_cp,obstacle_spec]
    exact ⟨b,l,d,k⟩
  obtain ⟨v,bv,e,_,g⟩ := realize_good ad c s m (w.2.2.1 i).1 (q_mem b) p u eq.symm
  exact (z _ _ bv b e).mp ((w.2.2.1 i).2 _ g)

end IU8101.FO.Probability

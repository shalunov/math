import IU891Last

/-! Last blocks on the same realization as the retained first inversion. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k : N M}
variable {p x y B C E : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000


variable {W T : Word M} {F G X Y U L s t : M.obj}

theorem keep_event (v : Ultra M X U) (u : Ultra M Y L)
    (r : Realizes M X U Y L F) {P : M.obj → Prop} (d : D (base M) P) :
    Big M L P ↔ Big M U (fun x => P (read M F x)) := by
  apply IU882.big_pull v u r.graph _ d
  intro B h
  have e : IU882.inv M X F B = pull M X F B :=
    M.ext _ _ fun x => (IU882.inv_spec _ _ _ _).trans (mem_pull _ _ _ _).symm
  rw [e,r.push _ h]

def observed (W : Word M) (F G : M.obj) :=
  graphOn M W.outcomes (fun p => read M G (read M F p))

theorem observed_read (hp : M.mem p W.outcomes) (F G : M.obj) :
    read M (observed W F G) p = read M G (read M F p) :=
  rd_graph ((V.const G).rd ((V.const F).rd (V.root M))) hp

theorem observed_last (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (u : Ultra M Y L) (m : Realizes M T.outcomes T.full Y L G)
    (hy : M.mem y Y) (free : ∀ t, M.mem t Y → Big M L (fun q => q ≠ t)) :
    ∃ k, EndsAt W.w W.n Y (observed W F G) y k := by
  apply last_block W.valid _ hy
  · intro t ht
    have d := ((V.root M).eq (V.const t)).neg
    have p := (keep_event (wordUltra T.valid) u m d).mp (free _ ht)
    have q := (keep_event (wordUltra W.valid) (wordUltra T.valid) r
      (((V.const G).rd (V.root M)).eq (V.const t)).neg).mp p
    apply (wordUltra W.valid).mono q
    intro x hx g
    rw [observed_read (W:=W) hx]
    exact g
  · exact maps_graph ((V.const G).rd ((V.const F).rd (V.root M)))
      (fun _ hx => m.graph.2 _ (r.graph.2 _ hx))

theorem row_free (h : T.site j t) (y) (hy : M.mem y (degrees M)) :
    Big M (rowLaw T.w j t) (fun q => q ≠ y) := by
  obtain ⟨a,rfl⟩ := (mem_degrees _).mp hy
  have z := T.random j h.1 h.2.1
  rw [row_eval T.valid h.1 z h.2.2 ((V.root M).eq (V.const (degree a))).neg,
    coins_event T.valid h.1 z (((V.root M).rd (V.const _)).eq (V.const _)).neg]
  let table := graphOn M M.omega (fun c => (downReal M a (asN M c)).v)
  apply (Slots.avoid_list table (asN M t)).mono
  intro x hx e
  rw [vector_get _ _ (show M.mem t (read M T.indices j.v) from h.2.2)] at e
  obtain ⟨b,hb⟩ := down_surj ((join_r _ _).trans ((degree_eq _ _).mp e).1)
  apply hx b
  rw [show table = _ from rfl,
    rd_graph (downV (RV.const a) (Num.norm (V.root M))).v b.ok,asN_v,hb]

theorem random_last (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.site j t) :
    ∃ k, EndsAt W.w W.n (degrees M)
      (observed W F (position T.w T.n j t)) (degree (T.par j t)) k :=
  observed_last r (row_ultra T.valid h.1 (T.random _ h.1 h.2.1) h.2.2)
    (position_law T.valid h.1 (T.random _ h.1 h.2.1) h.2.2)
    (in_degrees _) (row_free h)

def baseClass (M : Model.{u}) := IU882.cls (IU882.blank M)

theorem category_last (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.cat j) :
    ∃ k, EndsAt W.w W.n (IU882.Q M)
      (observed W F (coord T.w T.n j)) (baseClass M) k := by
  have c := T.category j h.1 h.2
  have g := coord_map T.valid h.1
  rw [c.domain] at g
  apply observed_last r c.measure.1 g ((IU882.q_spec _).mpr ⟨_,rfl⟩)
  intro t ht
  obtain ⟨a,rfl⟩ := (IU882.q_spec t).mp ht
  rw [cat_event c ((V.root M).eq (V.const _)).neg]
  exact IU882.residual_avoid a

theorem nested_prefix {w : Table M} (a : At w n p) (h : i ≤ j) (l : j ≤ n) :
    trunc i (trunc j p) = trunc i p := by
  apply tup_ext w (truncate w (truncate w a l) h) (truncate w a (ll h l))
  intro t ht
  rw [trunc_read _ ht,trunc_read _ ht,trunc_read _ (tll ht h)]

theorem prior_factor {a : N M} {g : M.obj}
    (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (hi : i < W.n) (hk : k < i)
    (m : Maps M (tuples W.w (S k)) (IU882.Q M) g)
    (e : Factors W.w W.n (observed W F (coord T.w T.n j)) (S k) g) :
    Earlier M W.full (priorAndBlock W.w W.n i) (tuples W.w i)
      F (twoBlocks T.w T.n a j) := by
  have l := Sle.mpr hk
  let b := graphOn M (tuples W.w i) (fun p => read M g (trunc (S k) p))
  have d := (V.const g).rd (truncV (Num.const (S k)) (V.root M))
  refine ⟨b,maps_graph d (fun _ hp => m.2 _
    ((mem_tuples W.w _ _).mpr (truncate W.w ((mem_tuples W.w _ _).mp hp) l))),?_⟩
  apply (wordUltra W.valid).mono e
  intro p hp eq
  have u := (mem_tuples W.w _ _).mp hp
  have q : M.mem (read M F p) (tuples T.w T.n) := r.graph.2 p hp
  have v := (mem_tuples T.w _ _).mp q
  have hq := (mem_tuples W.w _ _).mpr (truncate W.w u (le_of_lt hi))
  rw [observed_read (W:=W) hp,coord,rd_graph ((V.root M).rd (V.const _)) q] at eq
  rw [pair_read v,snd_pair,prior_read u,fst_pair,
    show read M b (trunc i p) = _ from rd_graph d hq,nested_prefix u l (le_of_lt hi)]
  exact eq

/-- On this very reduction a random position before a category output
cannot compute a source entry later than the category output's last block. -/
theorem forbidden_supplier {a : N M}
    (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (hs : W.site i s) (ht : T.site a t) (hj : T.cat j) (l : a < j)
    (last : EndsAt W.w W.n (IU882.Q M) (observed W F (coord T.w T.n j)) (baseClass M) k)
    (hk : k < i) :
    ¬ Supplies M W.full (priorAndBlock W.w W.n i) s F (position T.w T.n a t) := by
  intro supplies
  have z := source_projection W.valid hs.1 (W.random _ hs.1 hs.2.1)
  have b := target_projection T.valid l hj.1 (T.random _ ht.1 ht.2.1) (T.category _ hj.1 hj.2)
  apply no_first_inversion r z b hs.2.2 ht.2.2 _
    (prior_factor r hs.1 hk last.2.1 last.2.2.1)
  apply (wordUltra W.valid).mono supplies
  intro x hx e
  have y := (mem_tuples T.w _ _).mp (r.graph.2 x hx)
  unfold ComputesAt
  rw [pair_read y,fst_pair]
  rwa [position_read y] at e

end IU891.Ordered

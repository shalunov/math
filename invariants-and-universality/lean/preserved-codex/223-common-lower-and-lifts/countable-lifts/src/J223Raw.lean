import J223Selection
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Path
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO hiding Same
variable {p q e R : M.obj}

/-- Exact application interface of the public Dyadic.sample_null.
Only the omega source will be used. -/
def TapeLaw (M : Model.{u}) :=
  ∀ {P : M.obj → Prop},
    IU821FO.Region M (fun x => P (sample M.omega (ident M) x)) →
    (Null M M.omega P ↔ ∀ n, IU821FO.Thin (fun x => P (sample M.omega (ident M) x)) n)

def samplers (M : Model.{u}) (J e G : M.obj) :=
  array M J (fun j => array M (UniverseRows M M.omega) (fun r =>
    (stripe (view M (read M G (flatten M r).v)) (slot M e j)).v))

theorem raw_spec (G e : M.obj) (hj : M.mem j J) (hr : Rows M M.omega r) :
    Raw M (read M (samplers M J e G) j) r =
      degree (stripe (view M (read M G (flatten M r).v)) (slot M e j)) := by
  let f := fun j r => (stripe (view M (read M G (flatten M r).v)) (slot M e j)).v
  have d : V (base M) (fun j => array M (UniverseRows M M.omega) (f j)) := by
    apply V.pick (r:=fun j => ArrayOf M (UniverseRows M M.omega) (f j)) (V.const _)
    unfold ArrayOf f slot
    repeat' first | with_reducible apply stripeD | with_reducible apply flattenD | cp223step
  have u : V (base M) (f j) := by
    unfold f slot
    repeat' first | with_reducible apply stripeD | with_reducible apply flattenD | cp223step
  unfold Raw samplers
  rw [array_read (array_spec d) hj,array_read (array_spec u) (rows_bound hr)]
  unfold f
  rw [view_eq]

theorem gather (hp : Emb M I p) : Into M I M.omega (read M p) :=
  ⟨by fo,hp.1,hp.2⟩

theorem gather_sample (hp : Emb M I p) (x : Real M) :
    sel M I (sample M.omega (ident M) x) (read M p) = sample I p x := by
  apply rows_eq (sel_rows (gather hp).1 _) (sample_rows _ _ _)
  intro i hi
  rw [sel_at (gather hp).1 _ hi,sample_at (hp.1 i hi),sample_at hi,serial,ident_at (hp.1 i hi)]
  rfl

def Realization (M : Model.{u}) (I J p a H R : M.obj) :=
  Typical M M.omega (fun t => ∀ j, M.mem j J →
    Raw M (read M R j) t = Output M I a (read M H j) (sel M I t (read M p)))

theorem realize_selector (tape : TapeLaw M) (hp : Emb M I p) (g : Selector M I J p e a H G) :
    Realization M I J p a H (samplers M J e G) := by
  obtain ⟨C,E,b,s,w⟩ := g
  let T := fun r => ¬ ∀ j, M.mem j J →
    Raw M (read M (samplers M J e G) j) r = Output M I a (read M H j) (sel M I r (read M p))
  have d : IU821FO.Region M (fun x => T (sample M.omega (ident M) x)) := by
    intro Γ A x q
    have l := sampleD q M.omega (ident M)
    unfold T Raw Output
    repeat' first | with_reducible apply d_sel | cp223step
    all_goals first | exact l.up | exact l.up.up
  apply (tape d).mpr
  intro n
  refine ⟨E,s n,?_⟩
  intro x bad
  apply byContradiction
  intro h
  obtain ⟨y,v⟩ := b.2.1 x
  have k : read M G x.v = y.v := by
    apply pick_spec (p:=M.atPair G x.v) v
    intro z hz
    obtain ⟨t,r,m,f⟩ := (b.1 _).mp hz
    obtain ⟨u,o⟩ := op_inj (M:=M) m
    obtain rfl := Real.ext u
    exact o.trans (b.2.2 x r y ((IU821FO.read_rel b.1).mpr f) v)
  apply bad
  intro j hj
  rw [raw_spec _ _ hj (sample_rows _ _ _),unwind,k,view_eq,gather_sample hp]
  exact w x y (fun a => h (a n)) v j hj

theorem realization_lift (sec : Sections M) (hp : Emb M I p)
    (r : Realization M I J p a H R) : Lift M I J a H M.omega R := by
  intro j hj B
  let Q := fun t => M.mem (Output M I a (read M H j) t) B
  apply Iff.trans (pull_iff sec (countable_omega M) (gather hp) (P:=Q)
    (by unfold Q Output; repeat' first | with_reducible apply d_sel | cp223step)).symm
  apply eq_rates
  apply r.imp
  intro t _ h
  rw [h j hj]

theorem raw_exists (ad : AD M) (sec : Sections M) (tape : TapeLaw M)
    (f : Family M I J H) (hp : Emb M I p) (he : Emb M J e) (a : M.obj) :
    ∃ G, Selector M I J p e a H G ∧
      Realization M I J p a H (samplers M J e G) ∧ Lift M I J a H M.omega (samplers M J e G) := by
  obtain ⟨G,u⟩ := selector ad f he p a
  have r := realize_selector tape hp u
  exact ⟨G,u,r,realization_lift sec hp r⟩

end IU223FO.Path

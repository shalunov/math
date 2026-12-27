import IU331Paint
/-! The same two refinements simultaneously transfer all internal arities. -/
open IU16410 IU823FO IU311Internal Classical
noncomputable section
namespace IU331
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : Γ → M.obj} {x y z s t Y f j e i I p q w n r u v B l : M.obj}
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500

theorem InputVec (h : Input M n t) : IU311Internal.Vector M n t :=
  ⟨h.1,fun a ha => (h.2.2 a ha).1⟩

theorem vAct (h : V A a) (k : V A b) (g : V A c) :
    V A (fun x => act M (a x) (b x) (c x)) := by
  unfold act; repeat' first | with_reducible apply vTab | step311

theorem Copy.tuple (J : Copy M Y j) (h : Input M n t) : Tuple M Y n (act M j n t) := by
  obtain ⟨a,b⟩ := act_spec (M:=M) j n t
  refine ⟨a,fun i k hi hk eq => ?_,fun i hi => ?_⟩
  · rw [b _ hi,b _ hk] at eq
    exact h.2.1 _ _ hi hk (J.inj _ _ ((dom _).mpr (h.2.2 _ hi)) ((dom _).mpr (h.2.2 _ hk)) eq)
  rw [b _ hi]
  exact J.maps _ (h.2.2 _ hi)

def via (M : Model.{u}) (j e : M.obj) :=
  tab M (domain M) fun s => read M j (read M e s)
theorem via_at (j e : M.obj) (h : X M s) :
    read M (via M j e) s = read M j (read M e s) :=
  (tab_spec (domain M) (f:=fun s => read M j (read M e s)) (by fo)).2 _ ((dom _).mpr h)

def Further (M : Model.{u}) (j k : M.obj) :=
  ∀ s, X M s → ∃ t, X M t ∧ read M k s = read M j t

theorem via_copy (J : Copy M Y j)
    (m : ∀ s, Xh M s → X M (read M e s)) (inj : Inj M (read M e)) :
    Copy M Y (via M j e) ∧ Further M j (via M j e) := by
  refine ⟨⟨(tab_spec (domain M) (f:=fun s => read M j (read M e s)) (by fo)).1,?_,?_⟩,
    fun s h => ⟨_,m _ h.1,via_at _ _ h⟩⟩
  · intro s t hs ht eq
    have a := (dom _).mp hs
    have b := (dom _).mp ht
    rw [via_at _ _ a,via_at _ _ b] at eq
    exact inj _ _ a.1 b.1 (J.inj _ _ ((dom _).mpr (m _ a.1)) ((dom _).mpr (m _ b.1)) eq)
  intro s hs
  rw [via_at _ _ hs]
  exact J.maps _ (m _ hs.1)

theorem Stage.further (K : Stage M Y f j e i p) (Q : IU311Internal.Copy M q l) :
    Copy M Y (via M (via M j e) q) ∧ Further M j (via M (via M j e) q) := by
  obtain ⟨a,b⟩ := via_copy K.copy (fun _ => ceMaps K.thin) (fun x y hx hy =>
    K.thin.injective _ _ ((CE321.Bridge.listed _).mp hx) ((CE321.Bridge.listed _).mp hy))
  obtain ⟨c,d⟩ := via_copy a Q.2.2.1 (fun x y hx hy =>
    Q.2.1 _ _ ((mem_setsH _ _).mpr hx) ((mem_setsH _ _).mpr hy))
  refine ⟨c,fun s hs => ?_⟩
  obtain ⟨u,hu,eq⟩ := d _ hs
  obtain ⟨v,hv,k⟩ := b _ hu
  exact ⟨_,hv,eq.trans k⟩

theorem via_act (j e : M.obj) (h : Input M n t) :
    act M (via M j e) n t = act M j n (act M e n t) := by
  apply On.ext (act_spec _ _ _).1 (act_spec _ _ _).1
  intro i hi
  rw [(act_spec _ _ _).2 i hi,(act_spec _ _ _).2 i hi,(act_spec _ _ _).2 i hi,
    via_at _ _ (h.2.2 i hi)]

theorem read_layer (f j e i : M.obj) (Q : IU311Internal.Copy M q l)
    (h : Input M n t) (ha : M.mem x n) :
    read M (rows M f n (act M (via M (via M j e) q) n t) i) x =
      see M f j e i (read M q (read M t x)) := by
  rw [row _ _ _ ha,(act_spec _ _ _).2 _ ha,via_at _ _ (h.2.2 x ha),
    via_at _ _ (Q.2.2.1 _ (h.2.2 x ha).1)]
  rfl

/-- If a node occurs anywhere, its whole column is the meet indexed by
one finite block support. Conversely each nonempty meet has a node. -/
theorem node_meets (K : Stage M Y f j e i p) (Q : IU311Internal.Copy M q l)
    (U : Free M f j e i p q) (h : Input M n t)
    (link : ∀ a, M.mem a n → read M u a = see M f j e i (read M q (read M t a)))
    (B : M.obj) (ne : B ≠ M.empty) :
    (∃ x, CE321.col M n u x = B) ↔ Shape M n t B := by
  have hx (a) (ha : M.mem a n) := (h.2.2 a ha).1
  have qx (a) (ha : M.mem a n) := (Q.2.2.1 _ (hx a ha)).1
  have hit : ∃ a, M.mem a B := by
    apply byContradiction
    intro k
    exact ne (M.ext _ _ fun a => iff_of_false (fun p => k ⟨a,p⟩) (M.empty_spec a))
  obtain ⟨a,ha⟩ := hit
  have column (F x) (an : M.mem a n) (ax : M.mem x (see M f j e i (read M q (read M t a))))
      (b : part M (singleOp M f j e i p) q F (bits M p x)) :
      Meet M n t F (CE321.col M n u x) := by
    intro k
    rw [CE321.mem_col]
    apply and_congr_right
    intro hk
    rw [link _ hk,← K.same (qx a an) (qx k hk) ax,U.columns _ _ b _ (hx k hk)]
    rfl
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨an,ax⟩ := (CE321.mem_col _ _ _ _).mp ha
    rw [link a an] at ax
    obtain ⟨F,sm,s,b⟩ := U.covers _ (hx a an) _ ((label _ _ _ _ _ _ _).mpr ⟨x,ax,rfl⟩)
    exact .inr ⟨F,sm,CE321.subtrans s (hx a an).sub,column _ _ an ax b⟩
  · rintro (eq|⟨F,sm,sub,meet⟩)
    · exact (ne eq).elim
    obtain ⟨an,ss⟩ := (meet a).mp ha
    obtain ⟨C,hC,m⟩ := U.rich F sm sub
    obtain ⟨g,_,_,mg⟩ := hC.2
    have b := (m _).mp (mg _ M.infinity.1.1)
    obtain ⟨x,ax,eq⟩ := (label _ _ _ _ _ _ _).mp ((U.columns _ _ b _ (hx a an)).mpr ss)
    rw [eq] at b
    exact ⟨x,M.ext _ _ fun z => (column _ _ an ax b z).trans (meet z).symm⟩

theorem shape_eq (K : Stage M Y f j e i p) (Q : IU311Internal.Copy M q l)
    (U : Free M f j e i p q) (h : Input M n t)
    (link : ∀ a, M.mem a n → read M u a = see M f j e i (read M q (read M t a))) :
    closure M n u = CE321.shape M n t := by
  have inc := CE321.in_shape (M:=M) n t
  apply CE321.subeq
  · intro B hB
    refine ((closed _ _ _).mp hB).2 _ ⟨⟨inc.1,inc.2.1,inc.2.2.1⟩,fun x => ?_⟩
    by_cases z : CE321.col M n u x = M.empty
    · rw [z]; exact inc.1
    exact (CE321.Bridge.shape_iff _ _ _).mpr ((node_meets K Q U h link _ z).mp ⟨x,rfl⟩)
  · intro B hB
    by_cases z : B = M.empty
    · rw [z]; exact (inside _ _).1.1
    obtain ⟨x,rfl⟩ := (node_meets K Q U h link _ z).mpr ((CE321.Bridge.shape_iff _ _ _).mp hB)
    exact (inside _ _).2 x

def Aligned (M : Model.{u}) (f j : M.obj) :=
  ∀ n, M.mem n M.omega → ∀ t, Input M n t →
    paint M f n (act M j n t) = CE321.shape M n t

theorem alignment (K : Stage M Y f j e i p) (Q : IU311Internal.Copy M q l)
    (U : Free M f j e i p q) : Aligned M f (via M (via M j e) q) := by
  intro n _ t h
  let v := act M (via M (via M j e) q) n t
  have link (k) (x) (hx : M.mem x n) := read_layer f j e k Q h hx
  have hq (x) (hx : M.mem x n) := (Q.2.2.1 _ (h.2.2 x hx).1).1
  have inj : Injects M n (rows M f n v i) := by
    intro x y hx hy eq
    rw [link _ _ hx,link _ _ hy] at eq
    exact (act_input Q (InputVec h) h.2.1).2.1 _ _ hx hy (by
      rw [(act_spec _ _ _).2 _ hx,(act_spec _ _ _).2 _ hy]
      exact K.first.2.1 _ _ (hq _ hx) (hq _ hy) eq)
  by_cases few : ∀ a b, M.mem a n → M.mem b n → a = b
  · rw [fallback (by
      rintro ⟨k,hk⟩
      exact hk.2.1 fun a b ha hb => by rw [few a b ha hb])]
    apply M.ext
    intro x
    rw [M.power_spec]
    refine ⟨fun sub => ?_,fun m => ((CE321.mem_shape _ _ _).mp m).1⟩
    by_cases z : x = M.empty
    · rw [z]; exact (CE321.in_shape _ _).1
    have ex : ∃ a, M.mem a x := by
      exact byContradiction fun k => z (M.ext _ _ fun a =>
        iff_of_false (fun p => k ⟨a,p⟩) (M.empty_spec a))
    obtain ⟨a,ha⟩ := ex
    have r := CE321.subeq sub (fun b hb => (few a b (sub _ ha) hb) ▸ ha)
    rw [r]; exact (CE321.in_shape _ _).2.1
  have early : Early M f n v i := by
    refine ⟨K.first.1,fun same => few (fun a b ha hb => inj _ _ ha hb (same _ _ ha hb)),?_⟩
    intro k hk a b ha hb
    rw [link _ _ ha,link _ _ hb]
    exact K.first.2.2 k hk _ _ (hq _ ha) (hq _ hb)
  rw [chosen early,ite_eq_left inj]
  exact shape_eq K Q U h (link i)

end IU331

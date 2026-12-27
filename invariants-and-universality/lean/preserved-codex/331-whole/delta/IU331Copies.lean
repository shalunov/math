import IU331Orbits

/-! Internal tuples, ranges and fixed graphs. The family of ordinal
questions can mix ordered and unordered requests in one well-order. -/
open IU16410 IU823FO IU311Internal Classical
noncomputable section
namespace IU331
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : Γ → M.obj} {x y z s t Y f j k e i I p q w n r u v B l mask ar O : M.obj}
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

def Tuples (M : Model.{u}) (Y n : M.obj) := cut M (GraphBound M n Y) (Tuple M Y n)
def Bags (M : Model.{u}) (Y n : M.obj) := CE321.img M (Tuples M Y n) (bag M n)
def Colors (M : Model.{u}) (n : M.obj) := cut M (M.power (M.power n)) (Allowed M n)
def Orbits (M : Model.{u}) (n : M.obj) := CE321.img M (Colors M n) (orbit M n)
theorem vTuples (Y : M.obj) (h : V A a) : V A (fun x => Tuples M Y (a x)) := by
  unfold Tuples GraphBound plusSet
  repeat' first | with_reducible apply dTuple | step311
theorem vBags (Y : M.obj) (h : V A a) : V A (fun x => Bags M Y (a x)) := by
  unfold Bags
  repeat' first | with_reducible apply CE321.dimg | with_reducible apply vTuples |
    with_reducible apply vBag | step311
theorem vColors (h : V A a) : V A (fun x => Colors M (a x)) := by
  unfold Colors; repeat' first | with_reducible apply dAllowed | step311
theorem vOrbits (h : V A a) : V A (fun x => Orbits M (a x)) := by
  unfold Orbits
  repeat' first | with_reducible apply CE321.dimg | with_reducible apply vColors |
    with_reducible apply vOrbit | step311

theorem tuples (Y n t : M.obj) : M.mem t (Tuples M Y n) ↔ Tuple M Y n t := by
  rw [Tuples,mem_cut _ (dTuple (.const _) (.const _) (V.root _))]
  exact ⟨And.right,fun h => ⟨graph_bound h.1 h.2.2,h⟩⟩
theorem bags (Y n s : M.obj) : M.mem s (Bags M Y n) ↔
    ∃ t, Tuple M Y n t ∧ s = bag M n t := by
  rw [Bags,CE321.mem_img _ (vBag (.const _) (V.root M))]
  simp only [tuples]
theorem colors (n B : M.obj) : M.mem B (Colors M n) ↔ Allowed M n B := by
  rw [Colors,mem_cut _ (dAllowed (.const _) (V.root _))]
  exact ⟨And.right,fun h => ⟨(M.power_spec _ _).mpr h.1,h⟩⟩
theorem orbits (n B : M.obj) : M.mem B (Orbits M n) ↔
    ∃ C, Allowed M n C ∧ B = orbit M n C := by
  rw [Orbits,CE321.mem_img _ (vOrbit (.const _) (V.root M))]
  simp only [colors]

def Within (M : Model.{u}) (j n t : M.obj) := M.sub (bag M n t) (bag M (domain M) j)
theorem dWithin (j : M.obj) (h : V A a) (k : V A b) :
    D A (fun x => Within M j (a x) (b x)) := dSub (vBag h k) (.const _)

theorem lift (J : Copy M Y j) (a : Tuple M Y n t) (h : Within M j n t) :
    ∃ w, Input M n w ∧ act M j n w = t := by
  obtain ⟨w,on,r⟩ := map_exists n (vInverse (domain M) j ((V.const t).rd (V.root M)))
  have u (x) (hx : M.mem x n) : X M (read M w x) ∧ read M j (read M w x) = read M t x := by
    rw [r _ hx,← dom]
    exact inverse_at J.inj (h _ ((in_bag _ _ _).mpr ⟨_,hx,rfl⟩))
  refine ⟨w,⟨on,?_,fun x hx => (u x hx).1⟩,On.ext (act_spec _ _ _).1 a.1 ?_⟩
  · intro x y hx hy e
    apply a.2.1 _ _ hx hy
    rw [← (u x hx).2,← (u y hy).2,e]
  exact fun x hx => ((act_spec _ _ _).2 _ hx).trans (u x hx).2

theorem within_act (j : M.obj) (a : Input M n t) : Within M j n (act M j n t) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (in_bag _ _ _).mp hz
  exact (in_bag _ _ _).mpr ⟨_,(dom _).mpr (a.2.2 _ hx),(act_spec _ _ _).2 _ hx⟩

def Covers (M : Model.{u}) (Y f j : M.obj) :=
  ∀ n, M.mem n M.omega →
    (∀ B, Allowed M n B → ∃ t, Tuple M Y n t ∧ Within M j n t ∧ paint M f n t = B) ∧
    ∀ C, M.mem C (Orbits M n) → ∃ s, M.mem s (Bags M Y n) ∧
      M.sub s (bag M (domain M) j) ∧ unordered M Y f n s = C

theorem covers (K : Copy M Y k) (sub : Further M j k) (a : Aligned M f k) : Covers M Y f j := by
  intro n hn
  have hit (B) (h : Allowed M n B) :
      ∃ t, Tuple M Y n t ∧ Within M j n t ∧ paint M f n t = B := by
    obtain ⟨t,g,e⟩ := realize hn h
    refine ⟨_,K.tuple g,?_,(a _ hn t g).trans e⟩
    intro z hz
    obtain ⟨s,hs,rfl⟩ := (in_bag _ _ _).mp (within_act k g z hz)
    obtain ⟨v,hv,b⟩ := sub _ ((dom _).mp hs)
    exact (in_bag _ _ _).mpr ⟨_,(dom _).mpr hv,b⟩
  refine ⟨hit,fun C hc => ?_⟩
  obtain ⟨B,h,rfl⟩ := (orbits _ _).mp hc
  obtain ⟨t,g,s,rfl⟩ := hit B h
  exact ⟨_,(bags _ _ _).mpr ⟨_,g,rfl⟩,s,descent _ g⟩

/-- Both rosters exist as single functions on the model's omega. -/
def Fixed (M : Model.{u}) (Y f R U : M.obj) :=
  On M M.omega R ∧ On M M.omega U ∧ ∀ n, M.mem n M.omega →
    On M (Tuples M Y n) (read M R n) ∧ On M (Bags M Y n) (read M U n) ∧
    (∀ t, Tuple M Y n t → read M (read M R n) t = paint M f n t ∧
      Allowed M n (paint M f n t) ∧
      read M (read M U n) (bag M n t) = orbit M n (paint M f n t) ∧
      ∀ p, Perm M n p → paint M f n (act M t n p) = move M n p (paint M f n t)) ∧
    (∀ s, M.mem s (Bags M Y n) → read M (read M U n) s = unordered M Y f n s ∧
      M.mem (unordered M Y f n s) (Orbits M n)) ∧
    (∀ B, M.mem B (Colors M n) → ∃ t, Tuple M Y n t ∧ read M (read M R n) t = B) ∧
    ∀ C, M.mem C (Orbits M n) → ∃ s, M.mem s (Bags M Y n) ∧ read M (read M U n) s = C

theorem fixed (h : Covers M Y f j) : ∃ R U, Fixed M Y f R U := by
  obtain ⟨R,r,rr⟩ := map_exists M.omega
    (f:=fun n => tab M (Tuples M Y n) (paint M f n)) (by
      apply vTab; exact vTuples _ (V.root M)
      exact vPaint (.const _) (V.root M).up (.last _))
  obtain ⟨U,u,uu⟩ := map_exists M.omega
    (f:=fun n => tab M (Bags M Y n) (unordered M Y f n)) (by
      apply vTab; exact vBags _ (V.root M)
      exact vUnordered _ _ (V.root M).up (.last _))
  refine ⟨R,U,r,u,fun n hn => ?_⟩
  rw [rr _ hn,uu _ hn]
  obtain ⟨a,b⟩ := tab_spec (Tuples M Y n) (vPaint (.const f) (.const n) (V.root M))
  obtain ⟨c,d⟩ := tab_spec (Bags M Y n) (vUnordered Y f (.const n) (V.root M))
  refine ⟨a,c,fun t ht => ⟨b _ ((tuples _ _ _).mpr ht),good _ _ _,
    (d _ ((bags _ _ _).mpr ⟨_,ht,rfl⟩)).trans (descent f ht),
    fun p P => equivariant f P (act_spec _ _ _).2⟩,fun s hs => ⟨d s hs,?_⟩,?_,?_⟩
  · obtain ⟨t,k,rfl⟩ := (bags _ _ _).mp hs
    exact (orbits _ _).mpr ⟨_,good _ _ _,descent _ k⟩
  · intro B hb
    obtain ⟨t,k,_,e⟩ := (h n hn).1 _ ((colors _ _).mp hb)
    exact ⟨t,k,(b _ ((tuples _ _ _).mpr k)).trans e⟩
  intro C hc
  obtain ⟨s,k,_,e⟩ := (h n hn).2 _ hc
  exact ⟨s,k,(d _ k).trans e⟩

/-- The tag mask marks exactly the operations defined on unordered inputs. -/
def question (M : Model.{u}) (mask ar O i t : M.obj) := read M (read M O i)
  (if M.mem i mask then bag M (read M ar i) t else t)
def Questions (M : Model.{u}) (Y I r mask ar O : M.obj) :=
  CE321.Well M I r ∧ On M I ar ∧ On M I O ∧ M.sub mask I ∧
  ∀ i, M.mem i I → M.mem (read M ar i) M.omega ∧
    On M (if M.mem i mask then Bags M Y (read M ar i) else Tuples M Y (read M ar i))
      (read M O i) ∧
    ∀ t, Tuple M Y (read M ar i) t → M.Ordinal (question M mask ar O i t)
theorem vQuestion (mask ar O : M.obj) (h : V A a) (k : V A b) :
    V A (fun x => question M mask ar O (a x) (b x)) := by
  unfold question
  repeat' first | with_reducible apply V.ite | with_reducible apply vBag | step311
theorem vInputs (h : V A a) : V A (fun x => Inputs M (a x)) := by
  unfold Inputs GraphBound plusSet
  repeat' first | with_reducible apply dInput | step311

def ask (M : Model.{u}) (j mask ar O i : M.obj) := tab M (Inputs M (read M ar i))
  fun t => question M mask ar O i (act M j (read M ar i) t)
theorem vAsk (j mask ar O : M.obj) (h : V A a) :
    V A (fun x => ask M j mask ar O (a x)) := by
  unfold ask
  repeat' first | with_reducible apply vTab | with_reducible apply vInputs |
    with_reducible apply vQuestion | with_reducible apply vAct | step311
theorem ask_spec (j mask ar O i : M.obj) :
    On M (Inputs M (read M ar i)) (ask M j mask ar O i) ∧
    ∀ t, Input M (read M ar i) t → read M (ask M j mask ar O i) t =
      question M mask ar O i (act M j (read M ar i) t) := by
  have h := tab_spec (Inputs M (read M ar i)) (vQuestion mask ar O (.const i)
    (vAct (.const j) (.const (read M ar i)) (V.root M)))
  exact ⟨h.1,fun _ u => h.2 _ ((mem_inputs _ _).mpr u)⟩

theorem pull_questions (J : Copy M Y j) (P : Questions M Y I r mask ar O) :
    ∃ L len ops, Family M L len ops M.Ordinal ∧
      ∀ i, M.mem i I → ∃ a, M.mem a L ∧ read M len a = read M ar i ∧
        read M ops a = ask M j mask ar O i := by
  obtain ⟨L,g,o,b,onto⟩ := CE321.Bridge.collapse P.1
  obtain ⟨len,t,ht⟩ := map_exists L ((V.const ar).rd ((V.const g).rd (V.root M)))
  obtain ⟨ops,u,hu⟩ := map_exists L (vAsk j mask ar O ((V.const g).rd (V.root M)))
  refine ⟨L,len,ops,⟨o,t,u,?_⟩,?_⟩
  · intro a ha
    rw [ht _ ha,hu _ ha]
    have h := P.2.2.2.2 _ (b _ ha)
    refine ⟨h.1,(ask_spec _ _ _ _ _).1,fun w hw => ?_⟩
    rw [(ask_spec _ _ _ _ _).2 _ hw]
    exact h.2.2 _ (J.tuple hw)
  intro i hi
  obtain ⟨a,ha,rfl⟩ := onto _ hi
  exact ⟨a,ha,ht _ ha,hu _ ha⟩

def Stable (M : Model.{u}) (Y f j I mask ar O : M.obj) :=
  ∀ i, M.mem i I → ∀ t u, Tuple M Y (read M ar i) t → Tuple M Y (read M ar i) u →
    Within M j (read M ar i) t → Within M j (read M ar i) u →
    paint M f (read M ar i) t = paint M f (read M ar i) u →
    question M mask ar O i t = question M mask ar O i u

theorem common (ad : AD M) (H : Host M Y f) (J : Copy M Y j)
    (P : Questions M Y I r mask ar O) :
    ∃ k, Copy M Y k ∧ Further M j k ∧ Aligned M f k ∧ Stable M Y f k I mask ar O := by
  obtain ⟨e,i,ce,g⟩ := first ad H J
  obtain ⟨p,hp⟩ := enumerate H J ce i
  have K : Stage M Y f j e i p := ⟨H,J,ce,g,hp⟩
  have j' := (via_copy J (fun _ => ceMaps ce) (fun x y hx hy =>
    ce.injective _ _ ((CE321.Bridge.listed _).mp hx) ((CE321.Bridge.listed _).mp hy))).1
  obtain ⟨L,len,ops,fam,link⟩ := pull_questions j' P
  obtain ⟨q,l,Q,ans,U⟩ := K.second ad fam
  obtain ⟨ck,sub⟩ := K.further Q
  have a := alignment K Q U
  refine ⟨_,ck,sub,a,?_⟩
  intro b hb t u ht hu wt wu eq
  obtain ⟨x,hx,rfl⟩ := lift ck ht wt
  obtain ⟨y,hy,rfl⟩ := lift ck hu wu
  have hn := (P.2.2.2.2 b hb).1
  rw [a _ hn x hx,a _ hn y hy] at eq
  obtain ⟨d,hd,r1,r2⟩ := link b hb
  have h := ans d hd x y
  rw [r1,r2] at h
  have v := h (InputVec hx) (InputVec hy) hx.2.1 hy.2.1 ((CE321.Bridge.same_iff _ _ _).mp eq)
  rw [(ask_spec _ _ _ _ _).2 _ (act_input Q (InputVec hx) hx.2.1),
    (ask_spec _ _ _ _ _).2 _ (act_input Q (InputVec hy) hy.2.1),
    ← via_act _ _ hx,← via_act _ _ hy] at v
  exact v
end IU331

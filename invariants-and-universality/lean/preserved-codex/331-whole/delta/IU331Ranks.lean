import IU311InternalOrdinalBank
import CEObjects

/-! §3.3.1, lines 400–414. Internal ranks on the transitive covers of
the given HC roots. All minima and all graph constructions use M's own
separation, replacement and foundation, including for nonstandard models. -/
open IU16410 IU823FO IU311Internal Classical
noncomputable section
namespace IU331
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : Γ → M.obj} {x y z T d f g i : M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem least {p : M.obj → Prop} (hp : D (base M) p)
    (hx : M.mem x T) (px : p x) :
    ∃ z, M.mem z T ∧ p z ∧ ∀ w, M.mem w z → M.mem w T → ¬ p w := by
  obtain ⟨s,hs⟩ := sep T hp
  obtain ⟨z,hz,h⟩ := M.foundation s (fun e => M.empty_spec x (e ▸ (hs _).mpr ⟨hx,px⟩))
  exact ⟨z,((hs z).mp hz).1,((hs z).mp hz).2,fun w hw wt p => h w hw ((hs w).mpr ⟨wt,p⟩)⟩

theorem dTrans (h : V A a) : D A (fun t => M.isTrans (a t)) := by
  unfold Sets.isTrans; obj311
theorem dOrd (h : V A a) : D A (fun t => M.Ordinal (a t)) := by
  unfold Sets.Ordinal
  repeat' first | with_reducible apply dTrans | step311
theorem vSucc (h : V A a) : V A (fun t => M.succ (a t)) := by
  unfold Sets.succ Sets.singleton; fo

def Ranked (M : Model.{u}) (d f : M.obj) :=
  M.isTrans d ∧ ∀ x, M.mem x d → M.Ordinal (read M f x) ∧
    ∀ i, M.mem i (read M f x) ↔ ∃ y, M.mem y x ∧ M.mem i (M.succ (read M f y))
def AtRank (M : Model.{u}) (x i : M.obj) :=
  ∃ d f, M.mem x d ∧ Ranked M d f ∧ i = read M f x
def rk (M : Model.{u}) (x : M.obj) := pick M.empty (AtRank M x)
def Good (M : Model.{u}) (x : M.obj) := ∃ i, AtRank M x i

theorem dRanked (h : V A a) (k : V A b) :
    D A (fun t => Ranked M (a t) (b t)) := by
  unfold Ranked
  repeat' first | with_reducible apply dTrans | with_reducible apply dOrd |
    with_reducible apply vSucc | step311
theorem dAt (h : V A a) (k : V A b) : D A (fun t => AtRank M (a t) (b t)) := by
  unfold AtRank; repeat' first | with_reducible apply dRanked | step311
theorem vRk (h : V A a) : V A (fun t => rk M (a t)) :=
  V.pick (.const _) (dAt h.up (.last _))
theorem dGood (h : V A a) : D A (fun t => Good M (a t)) := D.ex (dAt h.up (.last _))

theorem agree {s : M.obj} (h : Ranked M d f) (k : Ranked M s g)
    (p : M.mem x d) (q : M.mem x s) : read M f x = read M g x := by
  apply byContradiction
  intro ne
  obtain ⟨z,zd,⟨zs,bad⟩,min⟩ := least
    (p := fun z => M.mem z s ∧ read M f z ≠ read M g z) (by fo) p ⟨q,ne⟩
  apply bad
  apply M.ext
  intro i
  rw [(h.2 z zd).2,(k.2 z zs).2]
  apply exists_congr
  intro w
  apply and_congr_right
  intro wz
  have e : read M f w = read M g w := by
    exact byContradiction fun neq => min w wz (h.1 z zd w wz) ⟨k.1 z zs w wz,neq⟩
  rw [e]

theorem rank_read (h : Ranked M d f) (p : M.mem x d) : rk M x = read M f x := by
  apply pick_spec (p := AtRank M x) ⟨d,f,p,h,rfl⟩
  rintro i ⟨s,g,q,k,rfl⟩
  exact agree k h q p

theorem Good.child (h : Good M x) (e : M.mem y x) : Good M y := by
  obtain ⟨_,d,f,p,k,_⟩ := h
  exact ⟨_,d,f,k.1 x p y e,k,rfl⟩
theorem Good.ord (h : Good M x) : M.Ordinal (rk M x) := by
  obtain ⟨_,d,f,p,k,_⟩ := h
  rw [rank_read k p]
  exact (k.2 _ p).1
theorem Good.mem (h : Good M x) (i : M.obj) :
    M.mem i (rk M x) ↔ ∃ y, M.mem y x ∧ M.mem i (M.succ (rk M y)) := by
  obtain ⟨_,d,f,p,k,_⟩ := h
  rw [rank_read k p,(k.2 x p).2]
  exact exists_congr fun y => and_congr_right fun hy => by rw [rank_read k (k.1 x p y hy)]
theorem Good.lt (h : Good M x) (e : M.mem y x) : M.mem (rk M y) (rk M x) :=
  (h.mem _).mpr ⟨y,e,(in_succ_ordinal _ _ _).mpr (.inr rfl)⟩

def height (M : Model.{u}) (x : M.obj) :=
  M.sUnion (CE321.img M x fun y => M.succ (rk M y))
theorem vHeight (h : V A a) : V A (fun t => height M (a t)) :=
  (CE321.dimg h (p := fun _ y => M.succ (rk M y)) (vSucc (vRk (.last _)))).su
theorem height_spec (x i : M.obj) :
    M.mem i (height M x) ↔ ∃ y, M.mem y x ∧ M.mem i (M.succ (rk M y)) := by
  rw [height,M.union_spec]
  simp only [CE321.mem_img _ (vSucc (vRk (V.root M)))]
  constructor
  · rintro ⟨_,⟨y,h,rfl⟩,k⟩
    exact ⟨y,h,k⟩
  · rintro ⟨y,h,k⟩
    exact ⟨_,⟨y,h,rfl⟩,k⟩

theorem rank_exists (ht : M.isTrans T) (p : M.mem x T) : Good M x := by
  apply byContradiction
  intro bad
  obtain ⟨z,hz,nz,min⟩ := least (dGood (V.root M)).neg p bad
  obtain ⟨s,hs⟩ := sep T (p := fun w => Good M w ∨ w = z)
    ((dGood (V.root M)).or ((V.root M).eq (.const _)))
  have down (w) (hw : M.mem w s) (v) (hv : M.mem v w) : M.mem v T ∧ Good M v := by
    obtain ⟨wt,gw|rfl⟩ := (hs _).mp hw
    · exact ⟨ht _ wt _ hv,gw.child hv⟩
    · exact ⟨ht _ wt _ hv,byContradiction (min _ hv (ht _ wt _ hv))⟩
  have tr : M.isTrans s := fun w hw v hv =>
    (hs _).mpr ⟨(down w hw v hv).1,.inl (down w hw v hv).2⟩
  obtain ⟨a,_,ha⟩ := map_exists s (vHeight (V.root M))
  apply nz
  refine ⟨_,s,a,(hs z).mpr ⟨hz,.inr rfl⟩,⟨tr,?_⟩,rfl⟩
  intro w hw
  rw [ha w hw]
  constructor
  · apply union_ordinals
    intro b hb
    obtain ⟨v,hv,rfl⟩ := (CE321.mem_img _ (vSucc (vRk (V.root M))) _).mp hb
    exact ordinal_succ (down _ hw _ hv).2.ord
  · intro i
    rw [height_spec]
    apply exists_congr
    intro v
    apply and_congr_right
    intro hv
    have e := M.ext _ _ fun i => ((down w hw v hv).2.mem i).trans (height_spec v i).symm
    rw [ha v (tr w hw v hv),e]

def Hull (M : Model.{u}) (y T : M.obj) :=
  M.mem y T ∧ M.isTrans T ∧ ∀ d, M.mem y d → M.isTrans d → M.sub T d
def tc (M : Model.{u}) (y : M.obj) := pick M.empty (Hull M y)
theorem vTc (h : V A a) : V A (fun t => tc M (a t)) := by
  unfold tc Hull
  apply V.pick (.const _)
  repeat' first | with_reducible apply dTrans | step311

/-- A countable transitive cover of the root, with its enumeration in M.
This allows finite sets and repeated entries. -/
def HC (M : Model.{u}) (y : M.obj) :=
  ∃ T p, M.mem y T ∧ M.isTrans T ∧ On M M.omega p ∧
    ∀ z, M.mem z T ↔ ∃ n : N M, read M p n.v = z

theorem HC.hull (h : HC M y) : Hull M y (tc M y) := by
  obtain ⟨s,_,hs,tr,_⟩ := h
  obtain ⟨t,ht⟩ := sep s (p := fun x => ∀ d, M.mem y d → M.isTrans d → M.mem x d)
    (by repeat' first | with_reducible apply dTrans | step311)
  have k : Hull M y t := by
    refine ⟨(ht _).mpr ⟨hs,fun _ h _ => h⟩,?_,fun d hy hd x hx => ((ht x).mp hx).2 d hy hd⟩
    intro a ha b hb
    obtain ⟨as',u⟩ := (ht a).mp ha
    exact (ht b).mpr ⟨tr _ as' _ hb,fun d hy hd => hd _ (u d hy hd) _ hb⟩
  have e : tc M y = t := pick_spec k fun d hd =>
    M.ext _ _ fun x => ⟨hd.2.2 t k.1 k.2.1 x,k.2.2 d hd.1 hd.2.1 x⟩
  rwa [e]

theorem HC.enum (h : HC M y) :
    ∃ p, On M M.omega p ∧ ∀ x, M.mem x (tc M y) ↔ ∃ n : N M, read M p n.v = x := by
  have a := h.hull
  obtain ⟨s,p,hs,tr,_,hp⟩ := h
  obtain ⟨q,hq,r⟩ := map_exists M.omega (f := fun i =>
    if M.mem (read M p i) (tc M y) then read M p i else y) (by apply V.ite <;> fo)
  refine ⟨q,hq,fun x => ⟨fun hx => ?_,?_⟩⟩
  · obtain ⟨i,e⟩ := (hp x).mp (a.2.2 s hs tr _ hx)
    exact ⟨i,by rw [r i.v i.ok,e,ite_eq_left hx]⟩
  · rintro ⟨i,rfl⟩
    rw [r i.v i.ok]
    split
    · assumption
    · exact a.1

def layer (M : Model.{u}) (y i : M.obj) :=
  cut M (tc M y) (fun z => rk M z = i)
theorem vLayer (h : V A a) (k : V A b) :
    V A (fun t => layer M (a t) (b t)) :=
  vCut (p := fun t z => rk M z = b t) (vTc h) ((vRk (.last _)).eq k.up)
theorem mem_layer (y i x : M.obj) :
    M.mem x (layer M y i) ↔ M.mem x (tc M y) ∧ rk M x = i :=
  mem_cut _ ((vRk (V.root M)).eq (.const _)) _

theorem HC.good (h : HC M y) : Good M y := rank_exists h.hull.2.1 h.hull.1
theorem HC.top (h : HC M y) (hx : M.mem x (tc M y)) :
    x = y ∨ M.mem (rk M x) (rk M y) := by
  obtain ⟨s,hs⟩ := sep (tc M y)
    (p := fun z => z = y ∨ M.mem (rk M z) (rk M y))
    (by repeat' first | with_reducible apply vRk | step311)
  have tr : M.isTrans s := by
    intro a ha b hb
    obtain ⟨ht,or⟩ := (hs a).mp ha
    have lt := (rank_exists h.hull.2.1 ht).lt hb
    refine (hs b).mpr ⟨h.hull.2.1 _ ht _ hb,.inr ?_⟩
    rcases or with rfl|k
    · exact lt
    · exact h.good.ord.1 _ k _ lt
  exact ((hs x).mp (h.hull.2.2 s ((hs y).mpr ⟨h.hull.1,.inl rfl⟩) tr x hx)).2

theorem HC.root (h : HC M y) (x : M.obj) : M.mem x (layer M y (rk M y)) ↔ x = y := by
  rw [mem_layer]
  exact ⟨fun ⟨p,q⟩ => (h.top p).resolve_right (fun k => no_self M _ (q ▸ k)),
    by rintro rfl; exact ⟨h.hull.1,rfl⟩⟩

theorem recover (h : HC M y) (k : HC M z)
    (same : layer M y (rk M y) = layer M z (rk M y))
    (rev : layer M y (rk M z) = layer M z (rk M z)) : y = z := by
  have a := (mem_layer z (rk M y) y).mp (same ▸ (h.root y).mpr rfl)
  have b := (mem_layer y (rk M z) z).mp (rev.symm ▸ (k.root z).mpr rfl)
  rcases k.top a.1 with e|l
  · exact e
  rcases h.top b.1 with e|r
  · exact e.symm
  exact (no_self M _ (h.good.ord.1 _ r _ l)).elim

end IU331

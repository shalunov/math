import IU8101PProgress
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R E W O ν μ F x t : M.obj} {h : N M}

def Delta (M : Model.{u}) (X Dm W O : M.obj) :=
  Event (piChart M X Dm M.omega) W ∧ On M M.omega O ∧
  (∀ i : N M, (piChart M X Dm M.omega).IsOpen ((piChart M X Dm M.omega).test (read M O i.v))) ∧
  Decreasing M O ∧ Falls M O W

def candidates (M : Model.{u}) (X Dm ν W O : M.obj) (n j : N M) :=
  good M X (initial M n.v) ν (cylinder M X (initial M j.v) (nextTest M X Dm ν W (read M O n.v) j))

def Passing (M : Model.{u}) (X Dm E ν W O t : M.obj) (h : N M) :=
  ∀ n j : N M, h ≤ n → n < j → Pass M X E (initial M n.v) (initial M j.v)
    (candidates M X Dm ν W O n j) (nextTest M X Dm ν W (read M O n.v) j) (rest M (initial M j.v) t)

def Lists (M : Model.{u}) (X Dm E F : M.obj) :=
  ∀ n : N M, Enumerates M X Dm E (initial M n.v) (read M F (cp 0 n).v)

theorem lists_for (ad : AD M) (c : CBER M X Dm C R E) (ht : M.mem t (Q M X E M.omega)) :
    ∃ x F, M.mem x (Part M X M.omega) ∧ q M X E M.omega x = t ∧ Lists M X Dm E F := by
  obtain ⟨y,_,L,b,e,_,u⟩ := fixed_tuple_windows ad c ht
  refine ⟨y,L,b,e,fun n => ?_⟩
  have z := (u 0 n).1.2.1
  rwa [window_zero] at z

def node (M : Model.{u}) (x F : M.obj) (k : N M) :=
  read M (read M (read M F (cp 0 (lo k)).v) (hi k).v) (rest M (initial M (lo k).v) x)

theorem vNode (x F : M.obj) {k : Γ → N M} (n : Num A k) :
    V A (fun z => node M x F (k z)) :=
  (((V.const _).rd ((Num.const 0).cp n.lo).v).rd n.hi.v).rd (restV (prefixV n.lo.v) (V.const _))

theorem listed (f : Lists M X Dm E F) (b : M.mem x (Part M X M.omega)) (y : q M X E M.omega x = t)
    (k : N M) : M.mem (node M x F k) (Part M X (initial M (lo k).v)) ∧
      q M X E (initial M (lo k).v) (node M x F k) = rest M (initial M (lo k).v) t := by
  have u := ((f (lo k)).2.2 _ (rest_mem (prefix_sub (lo k)) b) _).mpr ⟨hi k,rfl⟩
  exact ⟨u.1,u.2.symm.trans ((q_rest (prefix_sub _) _ _ _).trans (congrArg _ y))⟩

theorem locate (f : Lists M X Dm E F) (b : M.mem x (Part M X M.omega)) (y : q M X E M.omega x = t)
    {n : N M} {r : M.obj} (a : M.mem r (Part M X (initial M n.v)))
    (e : q M X E (initial M n.v) r = rest M (initial M n.v) t) :
    ∃ k : N M, lo k = n ∧ node M x F k = r := by
  have u := (q_rest (prefix_sub n) X E x).trans ((congrArg _ y).trans e.symm)
  obtain ⟨i,l⟩ := ((f n).2.2 _ (rest_mem (prefix_sub n) b) r).mp ⟨a,u⟩
  exact ⟨cp n i,lo_cp _ _,by rwa [node,lo_cp,hi_cp]⟩

def Live (M : Model.{u}) (X ν W x F : M.obj) (h k : N M) :=
  h ≤ lo k ∧ M.mem (node M x F k) (good M X (initial M (lo k).v) ν W)

def Move (M : Model.{u}) (X Dm ν W O x F : M.obj) (k j : N M) :=
  lo k < lo j ∧ rest M (initial M (lo k).v) (node M x F j) = node M x F k ∧
    M.mem (node M x F j) (nextTest M X Dm ν W (read M O (lo k).v) (lo j))

theorem vNextTest (X Dm ν : M.obj) {W O : Γ → M.obj} {j : Γ → N M}
    (w : V A W) (o : V A O) (n : Num A j) :
    V A (fun z => nextTest M X Dm ν (W z) (O z) (j z)) :=
  vTapeMeet (boxesV X Dm (prefixV n.v) o) (vGood X ν (prefixV n.v) w)

theorem liveD (X ν W x F : M.obj) (h : N M) {k : Γ → N M} (n : Num A k) :
    D A (fun z => Live M X ν W x F h (k z)) :=
  ((Num.const _).le n.lo).and ((vNode x F n).mem (vGood X ν (prefixV n.lo.v) (V.const _)))

theorem moveD (X Dm ν W O x F : M.obj) {k j : Γ → N M} (n : Num A k) (d : Num A j) :
    D A (fun z => Move M X Dm ν W O x F (k z) (j z)) :=
  (n.lo.lt d.lo).and (((restV (prefixV n.lo.v) (vNode x F d)).eq (vNode x F n)).and
    ((vNode x F d).mem (vNextTest X Dm ν (V.const _) ((V.const O).rd n.lo.v) d.lo)))

def walk (M : Model.{u}) (X Dm ν W O x F : M.obj) (_ k : N M) :=
  pick 0 (Machine.Smallest (Move M X Dm ν W O x F k))

theorem walk_step (X Dm ν W O x F : M.obj) : Step (walk M X Dm ν W O x F) := by
  intro Δ B i k _ n
  apply Num.pick
  have j := Num.norm (V.last B)
  apply D.and (moveD _ _ _ _ _ _ _ n.up j)
  apply D.allN
  have d := Num.norm (V.last B.up)
  exact (d.lt j.up).imp (moveD _ _ _ _ _ _ _ n.up.up d).neg

theorem walk_move (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (w : Delta M X Dm W O)
    (f : Lists M X Dm E F) (b : M.mem x (Part M X M.omega)) (y : q M X E M.omega x = t)
    (u : Passing M X Dm E ν W O t h) {k : N M} (v : Live M X ν W x F h k) (i : N M) :
    Move M X Dm ν W O x F k (walk M X Dm ν W O x F i k) := by
  have l : M.sub W (read M O (lo k).v) := fun _ z => ((w.2.2.2.2 _).mp z) _
  obtain ⟨j,d,r⟩ := progress ad p s m w.1 (w.2.2.1 (lo k)) l _ v.2
  have a := listed f b y k
  obtain ⟨z,hz,ez,rz,mz⟩ := u (lo k) j v.1 d _ a.1 (by
    rw [rest_rest (prefix_mono (Or.inr d))];exact a.2) r
  obtain ⟨k',o,q⟩ := locate f b y hz ez
  have g : Move M X Dm ν W O x F k k' := by rw [Move,o,q];exact ⟨d,rz,mz⟩
  obtain ⟨r',g'⟩ := Machine.least (P:=Move M X Dm ν W O x F k)
    (moveD _ _ _ _ _ _ _ (Num.const k) (Num.norm (V.root M))) ⟨k',g⟩
  have e : walk M X Dm ν W O x F i k = r' := pick_spec g' (fun _ q' => Machine.Smallest.eq q' g')
  rw [e];exact g'.1

end IU8101.FO.Probability

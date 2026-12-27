import FreeWordStep16410

/-! Actual model-finite stack normalization, on the input's own word
domain and with its genuine internally coded state trace. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option maxRecDepth 6600

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

def Branch (M : ZFCModel.{0}) (opp l n i w v : M.obj) : Prop :=
  (M.mem i n ∧ ∃ a, M.atPair l i a ∧ Step M opp w a v) ∨ (¬M.mem i n ∧ w = v)

private theorem dBranch (M : ZFCModel.{0}) (opp l n i w v : Nat) :
    M.D (fun s => Branch M (s opp) (s l) (s n) (s i) (s w) (s v)) := by
  unfold Branch
  exact ((D.atom M i n).both (D.some ((D.atPair M (l+1) (i+1) 0).both
    (dStep M (opp+1) (w+1) 0 (v+1))))).either
    ((D.atom M i n).neg.both (D.equal M w v))

private def Advance (M : ZFCModel.{0}) (opp l n p q : M.obj) : Prop :=
  ∃ i w j v, p = M.ordered i w ∧ q = M.ordered j v ∧ j = M.succ i ∧ Branch M opp l n i w v

private theorem dAdvance (M : ZFCModel.{0}) (opp l n p q : Nat) :
    M.D (fun s => Advance M (s opp) (s l) (s n) (s p) (s q)) := by
  unfold Advance
  iterate 4 apply D.some
  exact (D.orderedEq M (p+4) 3 2).both ((D.orderedEq M (q+4) 1 0).both
    ((D.succEq M 1 3).both (dBranch M (opp+4) (l+4) (n+4) 3 2 0)))

private theorem advance_read {opp l n i w j v : M.obj} :
    Advance M opp l n (M.ordered i w) (M.ordered j v) ↔
      j = M.succ i ∧ Branch M opp l n i w v := by
  constructor
  · rintro ⟨k,x,s,y,ek,es,e,br⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj ek
    obtain ⟨rfl,rfl⟩ := ordered_inj es
    exact ⟨e,br⟩
  · exact fun ⟨e,br⟩ => ⟨i,w,j,v,rfl,rfl,e,br⟩

private theorem advance_graph {A W opp l n P : M.obj}
    (char : ∀ w, M.mem w W ↔ Code M A M.omega opp w)
    (L : M.Map l n A) (hP : M.Product M.omega W P) :
    ∃ f, M.Map f P P ∧ ∀ i w, M.mem i M.omega → M.mem w W →
      Advance M opp l n (M.ordered i w) (M.app f (M.ordered i w)) := by
  classical
  obtain ⟨f,hf⟩ := M.relate P P (push opp (push l (M.env n)))
    (fun s => Advance M (s 2) (s 3) (s 4) (s 0) (s 1)) (dAdvance M 5 6 7 0 1)
  change M.Rel P P f (Advance M opp l n) at hf
  obtain ⟨fm,read⟩ := Rel.map hf (fun p hp => by
    obtain ⟨i,w,hi,hw,rfl⟩ := (hP _).mp hp
    have one : ∃ z, M.mem z W ∧ Branch M opp l n i w z := by
      by_cases hn : M.mem i n
      · obtain ⟨z,hz,hstep⟩ := step_exists ((char _).mp hw) (L.2 _ hn).1
        exact ⟨z,(char _).mpr hz,.inl ⟨hn,_,(L.2 _ hn).2,hstep⟩⟩
      · exact ⟨w,hw,.inr ⟨hn,rfl⟩⟩
    obtain ⟨z,hz,hstep⟩ := one
    refine ⟨M.ordered (M.succ i) z,(hP _).mpr
      ⟨_,_,M.laws.infinity.1.2 _ hi,hz,rfl⟩,advance_read.mpr ⟨rfl,hstep⟩,?_⟩
    intro q hq rel
    obtain ⟨j,v,_,hv,rfl⟩ := (hP _).mp hq
    obtain ⟨e,br⟩ := advance_read.mp rel
    subst j
    have vz : v = z := by
      rcases br with ⟨hI,a,pa,ha⟩|⟨ni,e⟩ <;>
        rcases hstep with ⟨hJ,b,pb,hb⟩|⟨nj,e'⟩
      · have ab : a = b := (map_at L pa).symm.trans (map_at L pb)
        subst b
        exact step_unique ((char _).mp hw) ((char _).mp hv) ((char _).mp hz) ha hb
      · exact (nj hI).elim
      · exact (ni hJ).elim
      · exact e.symm.trans e'
    exact congrArg (M.ordered (M.succ i)) vz)
  exact ⟨f,fm,fun i w hi hw => read _ ((hP _).mpr ⟨i,w,hi,hw,rfl⟩)⟩

private def Located (M : ZFCModel.{0}) (u i w : M.obj) : Prop :=
  ∃ p, p = M.ordered i w ∧ M.atPair u i p

private theorem dLocated (M : ZFCModel.{0}) (u i w : Nat) :
    M.D (fun s => Located M (s u) (s i) (s w)) := by unfold Located; sets16410

private theorem located_read {u i w : M.obj} :
    Located M u i w ↔ M.atPair u i (M.ordered i w) :=
  ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

structure NormalScan (M : ZFCModel.{0}) (W opp l n u : M.obj) : Prop where
  map : M.Map u M.omega W
  start : M.app u M.empty = M.ordered M.empty M.empty
  read : ∀ i, M.mem i M.omega →
    Branch M opp l n i (M.app u i) (M.app u (M.succ i))

theorem NormalScan.step {W opp l n u A : M.obj} (L : M.Map l n A)
    (U : NormalScan M W opp l n u) (hn : M.mem n M.omega) {i : M.obj}
    (hi : M.mem i n) : Step M opp (M.app u i) (M.app l i) (M.app u (M.succ i)) := by
  rcases U.read i (M.omega_ord.1 _ hn _ hi) with ⟨_,a,pa,h⟩|⟨bad,_⟩
  · exact (map_at L pa).symm ▸ h
  · exact (bad hi).elim

/-- The actual reduced stack at the original length n, and a coded
trace of all the original push-or-cancel operations leading to it. -/
theorem normalize {A W opp l n : M.obj}
    (char : ∀ w, M.mem w W ↔ Code M A M.omega opp w)
    (L : M.Map l n A) (hn : M.mem n M.omega) :
    ∃ u, NormalScan M W opp l n u ∧ Code M A M.omega opp (M.app u n) := by
  obtain ⟨P,hP⟩ := M.cartesian M.omega W
  obtain ⟨f,fm,read⟩ := advance_graph char L hP
  let zero := M.ordered M.empty M.empty
  have zw : M.mem zero W := (char _).mpr (empty_code A opp)
  have start : M.mem (M.ordered M.empty zero) P :=
    (hP _).mpr ⟨_,_,M.laws.infinity.1.1,zw,rfl⟩
  obtain ⟨u,um,run⟩ := M.iterate fm start
  have init : Located M u M.empty zero := located_read.mpr run.1
  have next (i w : M.obj) (hi : M.mem i M.omega) (hw : M.mem w W) (p : Located M u i w) :
      ∃ z, M.mem z W ∧ Located M u (M.succ i) z ∧ Branch M opp l n i w z := by
    let s := M.ordered i w
    have ps := (hP s).mpr ⟨i,w,hi,hw,rfl⟩
    obtain ⟨j,z,_,hz,eq⟩ := (hP (M.app f s)).mp (fm.2 _ ps).1
    have req := read i w hi hw
    change Advance M opp l n s (M.app f s) at req
    rw [eq] at req
    obtain ⟨e,br⟩ := advance_read.mp req
    subst j
    have eᵤ := map_at um (located_read.mp p)
    have step := (run_eval M fm um run i hi).trans ((congrArg (M.app f) eᵤ).trans eq)
    exact ⟨z,hz,located_read.mpr (step ▸ (um.2 _ (M.laws.infinity.1.2 _ hi)).2),br⟩
  have good : ∀ i, M.mem i M.omega → ∃ w, M.mem w W ∧ Located M u i w := by
    refine M.induct (push W (M.env u))
      (fun s => ∃ w, M.mem w (s 1) ∧ Located M (s 2) (s 0) w)
      (D.some ((D.atom M 0 2).both (dLocated M 3 1 0))) ⟨zero,zw,init⟩ ?_
    rintro i hi ⟨w,hw,p⟩
    obtain ⟨z,hz,k,_⟩ := next i w hi hw p
    exact ⟨z,hz,k⟩
  obtain ⟨p,rel⟩ := M.relate M.omega W (M.env u)
    (fun s => Located M (s 2) (s 0) (s 1)) (dLocated M 5 0 1)
  have unique {i a b : M.obj} (ha : Located M u i a) (hb : Located M u i b) : a = b :=
    (ordered_inj ((map_at um (located_read.mp ha)).symm.trans (map_at um (located_read.mp hb)))).2
  obtain ⟨pm,rp⟩ := Rel.map rel (fun i hi => by
    obtain ⟨w,hw,h⟩ := good i hi
    exact ⟨w,hw,h,fun _ _ e => unique e h⟩)
  refine ⟨p,⟨pm,unique (rp _ M.laws.infinity.1.1) init,?_⟩,(char _).mp (pm.2 _ hn).1⟩
  intro i hi
  obtain ⟨z,_,loc,br⟩ := next i _ hi (pm.2 _ hi).1 (rp _ hi)
  have eq : z = M.app p (M.succ i) := unique loc (rp _ (M.laws.infinity.1.2 _ hi))
  rw [← eq]
  exact br

end IU16410.FreeWord

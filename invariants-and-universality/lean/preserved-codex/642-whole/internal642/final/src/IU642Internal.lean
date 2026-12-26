import IU823NoI

/-!
Internal harmonic quotient lifting and tests for §6.4.2.

All graphs, recursion and searches use the original arbitrary membership model.
The final two results give finite tests for supplied trees and obtain the
actual coded lift with rankings for every internally full set. They do not
produce the compressed tree in L[p] or prove the Jónsson assertions.
-/

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M}
variable {s : Fn M}

/-- At length n the denominator is n!, so the contribution of bit n
at denominator (n+1)! is exactly n! when the two bits differ. -/
def mul (a b : N M) := iter 0 (fun _ v => plus v a) b
def fac (n : N M) := iter 1 (fun i z => mul z (S i)) n
def delta (a b : Real M) (i : N M) := if bit a i = bit b i then 0 else fac i
def num (a b : Real M) (n : N M) :=
  iter 0 (fun i z => plus (mul z (S i)) (delta a b i)) n
def Harm (a b : Real M) := ∃ K, ∀ n, num a b n ≤ mul K (fac n)

theorem dmul (u : Num A i) (v : Num A j) : Num A (fun z => mul (i z) (j z)) := by
  unfold mul; fpure
theorem dfac (u : Num A i) : Num A (fun z => fac (i z)) := by
  unfold fac; repeat' first | with_reducible apply dmul | fo7
theorem ddelta (a : RV A x) (b : RV A y) (h : Num A i) :
    Num A (fun z => delta (x z) (y z) (i z)) :=
  Num.cond ((a.bit.call h).eq (b.bit.call h)) (Num.const _) (dfac h)
theorem dnum (a : RV A x) (b : RV A y) (h : Num A i) :
    Num A (fun z => num (x z) (y z) (i z)) :=
  Num.iter (s:=fun z i v => plus (mul v (S i)) (delta (x z) (y z) i))
    (Num.const _) h (by
      apply Num.add
      · apply dmul <;> fd
      exact ddelta a.up.up b.up.up (by fd))
theorem dharm (a : RV A x) (b : RV A y) : D A (fun z => Harm (x z) (y z)) := by
  unfold Harm
  apply D.exN; apply D.allN
  exact (dnum a.up.up b.up.up (by fo)).le (dmul (by fo) (dfac (by fo)))

theorem assoc (a b c : N M) : plus (plus a b) c = plus a (plus b c) := by
  apply D.ind (r:=fun i => plus (plus a b) i = plus a (plus b i)) _ _ _ c
  · fd
  · simp
  · intro j ih; rw [ps,ps,ps,ih]

theorem interchange (a b c d : N M) :
    plus (plus a b) (plus c d) = plus (plus a c) (plus b d) := by
  rw [assoc,← assoc b c d,comm b c,assoc,assoc]

theorem mul0 (a : N M) : mul a 0 = 0 :=
  iter_zero _ (s:=fun _ v => plus v a) (fun _ v => v.add (Num.const _))
theorem mulS (a b : N M) : mul a (S b) = plus (mul a b) a :=
  iter_succ _ (s:=fun _ v => plus v a) (fun _ v => v.add (Num.const _)) _
theorem zeroMul (n : N M) : mul 0 n = 0 := by
  apply D.ind (r:=fun n => mul 0 n = 0) _ (mul0 _) _ n
  · repeat' first | with_reducible apply dmul | fo7
  · intro j ih; rw [mulS,p0,ih]
theorem distribute (a b n : N M) : mul (plus a b) n = plus (mul a n) (mul b n) := by
  apply D.ind (r:=fun i => mul (plus a b) i = plus (mul a i) (mul b i)) _ _ _ n
  · repeat' first | with_reducible apply dmul | fo7
  · simp [mul0]
  · intro j ih; rw [mulS,mulS,mulS,ih,interchange]
theorem mulMono {a b : N M} (ab : a ≤ b) (n : N M) : mul a n ≤ mul b n := by
  apply D.ind (r:=fun i => mul a i ≤ mul b i) _ _ _ n
  · repeat' first | with_reducible apply dmul | fo7
  · rw [mul0,mul0]; exact refl _
  · intro j ih; rw [mulS,mulS]
    exact ll (monoL a ih) (monoR _ ab)

theorem nStep (a b : Real M) :
    Step (fun i z => plus (mul z (S i)) (delta a b i)) :=
  fun h k => (dmul k h.s).add (ddelta (RV.const a) (RV.const b) h)
theorem num0 (a b : Real M) : num a b 0 = 0 := iter_zero _ (nStep a b)
theorem numS (a b : Real M) (n : N M) :
    num a b (S n) = plus (mul (num a b n) (S n)) (delta a b n) :=
  iter_succ _ (nStep a b) _

theorem num_self (a : Real M) (n : N M) : num a a n = 0 := by
  apply D.ind (r:=fun i => num a a i = 0) _ (num0 _ _) _ n
  · apply Num.eq
    · apply dnum <;> fr
    fd
  · intro i ih; rw [numS,ih,zeroMul]; simp [delta]

theorem num_flip (a b : Real M) (n : N M) : num a b n = num b a n := by
  apply D.ind (r:=fun i => num a b i = num b a i) _ _ _ n
  · apply Num.eq <;> apply dnum <;> fr
  · rw [num0,num0]
  · intro i ih; rw [numS,numS,ih]; unfold delta; rw [eq_comm (a:=bit a i)]

theorem num_tri (a b c : Real M) (n : N M) :
    num a c n ≤ plus (num a b n) (num b c n) := by
  apply D.ind (r:=fun i => num a c i ≤ plus (num a b i) (num b c i)) _ _ _ n
  · repeat' first | with_reducible apply dnum | fo7
  · rw [num0,num0,num0,p0]; exact refl _
  intro i ih
  rw [numS,numS,numS,interchange (mul (num a b i) _),← distribute]
  apply ll (monoL _ (mulMono ih _))
  apply monoR
  unfold delta
  by_cases h : bit a i = bit b i
  · rw [h,ite_eq_left rfl,zp]; exact refl _
  rw [ite_eq_right h]
  split
  · exact zle _
  · exact leP _ _

theorem hr (a : Real M) : Harm a a :=
  ⟨0,fun n => by rw [num_self]; exact zle _⟩
theorem hs {a b : Real M} (h : Harm a b) : Harm b a := by
  obtain ⟨K,k⟩ := h
  exact ⟨K,fun n => by rw [num_flip]; exact k n⟩
theorem ht {a b c : Real M} (h : Harm a b) (k : Harm b c) : Harm a c := by
  obtain ⟨r,d⟩ := h
  obtain ⟨s,e⟩ := k
  refine ⟨plus r s,fun n => ?_⟩
  rw [distribute]
  exact ll (num_tri _ b _ _) (ll (monoL _ (d n)) (monoR _ (e n)))

def Members (a : Real M) (z : M.obj) :=
  ∀ t, M.mem t z ↔ ∃ b : Real M, t = b.v ∧ Harm a b
def cls (a : Real M) := pick M.empty (Members a)
theorem cls_spec (a : Real M) : Members a (cls a) := by
  have d : D (base M) (fun t => ∃ b : Real M, t = b.v ∧ Harm a b) := by
    apply D.exR; apply D.and
    · fr
    exact dharm (RV.const _) (RV.view (V.last _))
  obtain ⟨u,hu⟩ := sep (M.power M.omega) d
  have m : Members a u := by
    intro t; rw [hu]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨b,rfl,_⟩ := h
    exact (M.power_spec _ _).mpr b.sub
  unfold cls
  rw [pick_spec (p:=Members a) m (fun v hv => M.ext _ _ fun t => (hv t).trans (m t).symm)]
  exact m

theorem dcls (a : RV A x) : V A (fun z => cls (x z)) := by
  apply V.pick (r:=fun z t => Members (x z) t) (V.const _)
  unfold Members; apply D.all; apply D.iff
  · fo
  apply D.exR; apply D.and
  · fr
  exact dharm a.up.up.up (RV.view (V.last _))

theorem cls_eq (a b : Real M) : cls a = cls b ↔ Harm a b := by
  constructor
  · intro e
    have u : M.mem b.v (cls a) := by rw [e]; exact (cls_spec b _).mpr ⟨b,rfl,hr _⟩
    obtain ⟨z,h,k⟩ := (cls_spec a _).mp u
    rwa [← Real.ext h] at k
  · intro h
    apply M.ext
    intro t
    rw [cls_spec,cls_spec]
    exact ⟨fun ⟨z,e,d⟩ => ⟨z,e,ht (hs h) d⟩,fun ⟨z,e,d⟩ => ⟨z,e,ht h d⟩⟩

theorem quotient_exists (M : Model.{u}) :
    ∃ Q, ∀ z, M.mem z Q ↔ ∃ x : Real M, z = cls x := by
  have d : D (base M) (fun z => ∃ x : Real M, z = cls x) := by
    apply D.exR; apply V.eq; · fo
    exact dcls (RV.view (V.last _))
  obtain ⟨Q,q⟩ := sep (M.power (M.power M.omega)) d
  refine ⟨Q,fun z => ?_⟩
  rw [q]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,rfl⟩ := h
  apply (M.power_spec _ _).mpr
  intro b hb
  obtain ⟨y,rfl,_⟩ := (cls_spec x b).mp hb
  exact (M.power_spec _ _).mpr y.sub

/-- Internally full via a bijection between actual class objects. -/
structure Bijection (M : Model.{u}) (B J : M.obj) : Prop where
  subset : ∀ b, M.mem b B → ∃ y : Real M, b = cls y
  total : ∀ x : Real M, ∃ b, M.mem b B ∧ M.atPair J (cls x) b
  graph : ∀ z, M.mem z J → ∃ x : Real M, ∃ b, M.mem b B ∧ z = M.ordered (cls x) b
  single : ∀ a b c, M.atPair J a b → M.atPair J a c → b = c
  inject : ∀ a b c, M.atPair J a c → M.atPair J b c → a = b
  onto : ∀ b, M.mem b B → ∃ x : Real M, M.atPair J (cls x) b

def Full (M : Model.{u}) (B : M.obj) := ∃ J, Bijection M B J
def Rel (J : M.obj) (x y : Real M) := M.atPair J (cls x) (cls y)

theorem Bijection.all {B J : M.obj} (h : Bijection M B J) (a : Real M) :
    ∃ b, Rel J a b := by
  obtain ⟨z,hz,p⟩ := h.total a
  obtain ⟨b,rfl⟩ := h.subset _ hz
  exact ⟨b,p⟩

theorem Bijection.reduces {B J : M.obj} (h : Bijection M B J)
    {a b c d : Real M} (p : Rel J a b) (q : Rel J c d) :
    Harm a c ↔ Harm b d := by
  rw [← cls_eq,← cls_eq]
  unfold Rel at p q
  exact ⟨fun e => h.single _ _ _ p (by rwa [e]),fun e => h.inject _ _ _ p (by rwa [e])⟩

end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M}
variable {s : Fn M}

/-- Player I tries to falsify the proposed lift. The input follows
the two successive prefix extensions. II also emits one output bit. -/
def Loss (J : M.obj) (p q : Fn M) := ¬ Rel J (input p q) (witness q)

theorem dloss {p q : Γ → Fn M} (J : M.obj) (u : FnV A p) (v : FnV A q) :
    D A (fun a => Loss J (p a) (q a)) :=
  (((dcls (u.stream v).tape).ord (dcls v.response.tape)).mem (V.const J)).neg

def Entry (M : Model.{u}) (J z : M.obj) :=
  ∃ f g, z = M.ordered f g ∧ Graph (val M f) f ∧ Graph (val M g) g ∧
    Loss J (val M f) (val M g)

def Payoff (M : Model.{u}) (J W : M.obj) :=
  (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) ∧
  ∀ p q : Fn M, Inside p → Inside q →
    ((∃ z, pairPlay p q z ∧ M.mem z W) ↔ Loss J p q)

theorem payoff_exists (M : Model.{u}) (J : M.obj) : ∃ W, Payoff M J W := by
  let B := M.power (M.power (M.power M.omega))
  have d : D (base M) (Entry M J) := by
    unfold Entry
    repeat' first | with_reducible apply dloss | fo7
  obtain ⟨W,e⟩ := sep (M.power (M.power B)) d
  refine ⟨W,fun z hz => ?_,fun p q hp hq => ⟨?_,?_⟩⟩
  · obtain ⟨f,g,eq,u,v,_⟩ := ((e _).mp hz).2
    exact ⟨_,_,f,g,u,v,eq⟩
  · rintro ⟨z,⟨u,v,hp,hq,rfl⟩,hz⟩
    obtain ⟨f,g,eq,hf,hg,b⟩ := ((e _).mp hz).2
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
    rwa [hp.fun_eq,hq.fun_eq] at b
  · intro b
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    refine ⟨_,⟨_,_,hf,hg,rfl⟩,(e _).mpr ⟨?_,f,g,rfl,by rwa [hf.fun_eq],
      by rwa [hg.fun_eq],by rwa [hf.fun_eq,hg.fun_eq]⟩⟩
    apply (M.power_spec _ _).mpr
    intro x hx
    have fB : M.mem f B := graph_bound hf
    have gB : M.mem g B := graph_bound hg
    rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;>
      apply (M.power_spec _ _).mpr <;> intro y hy <;>
      rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;> assumption

def Strategy (J : M.obj) (s : Fn M) :=
  Inside s ∧ ∀ p q : Fn M, Inside p → Inside q →
    (∀ n, q n = s (cp (cp n (history p q n)) (p n))) →
    Rel J (input p q) (witness q)

theorem no_first {B J W : M.obj} (h : Bijection M B J) (hw : Payoff M J W) :
    ¬ Wins M W True := by
  rintro ⟨s,ds,win⟩
  obtain ⟨y,hy⟩ := h.all (Fusion.common s)
  have dy := bitIn y
  have dp := Fusion.first_in ds dy
  have dq := Fusion.second_in ds dy
  have loss := (hw.2 _ _ dp dq).mp ((win _ _ dp dq
    (fun n => by rw [ite_eq_left trivial]; exact Fusion.follows ds dy n)).mpr trivial)
  unfold Loss at loss
  rw [Fusion.fused ds dy,Fusion.given ds] at loss
  exact loss hy

theorem winning (ad : AD M) {B J : M.obj} (h : Bijection M B J) :
    ∃ W, Payoff M J W ∧ Wins M W False ∧ ∃ s, Strategy J s := by
  obtain ⟨W,hw⟩ := payoff_exists M J
  have w := (ad W hw.1).resolve_left (no_first h hw)
  refine ⟨W,hw,w,?_⟩
  obtain ⟨s,ds,win⟩ := w
  refine ⟨s,ds,fun p q hp hq follow => ?_⟩
  apply Classical.byContradiction
  intro bad
  exact (win _ _ hp hq (fun n => by rw [ite_eq_right (fun e : False => e)]; exact follow n)).mp
    ((hw.2 _ _ hp hq).mpr bad)

end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M}
variable {s : Fn M}

def Fits (a : Real M) (w : N M) :=
  ∀ i, i < lo w → bit a i = bool (look w i)
def Agree (a b : Real M) (n : N M) :=
  ∀ i, i < n → bit a i = bit b i

theorem dfits (a : RV A x) (d : Num A i) : D A (fun z => Fits (x z) (i z)) := by
  unfold Fits
  apply D.allN; apply D.imp
  · fd
  exact (a.bit.up.call (Num.norm (V.last _))).eq (d.up.look (Num.norm (V.last _))).bool

theorem dagree (a : RV A x) (b : RV A y) (d : Num A i) :
    D A (fun z => Agree (x z) (y z) (i z)) := by
  unfold Agree
  apply D.allN; apply D.imp
  · fd
  exact (a.bit.up.call (Num.norm (V.last _))).eq (b.bit.up.call (Num.norm (V.last _)))

theorem Fits.restrict {a : Real M} {v w : N M} (h : Fits a w) (e : Pre v w) :
    Fits a v := fun i hi => (h i (tll hi e.1)).trans (congrArg bool (e.2 i hi)).symm
theorem Fits.transfer {a b : Real M} {w l : N M} (h : Fits a w)
    (e : Agree a b l) (le : lo w ≤ l) : Fits b w :=
  fun i hi => (e i (tll hi le)).symm.trans (h i hi)

def initial (a : Real M) (n : N M) := tab n (bit a)
theorem initialFits (a : Real M) (n : N M) : Fits a (initial a n) := by
  intro i hi
  rw [initial,lo_tab] at hi
  rw [initial,look_tab (bitIn a) hi,bit_bool]

/-- The current state z pairs the history and prefix. Tests are indexed
by j = cp n z and include even unreachable histories. -/
def reply (s : Fn M) (j m : N M) := s (cp (cp (lo j) (lo (hi j))) m)
def later (s : Fn M) (j m : N M) := put (put (hi (hi j)) m) (lo (reply s j m))
def free (j v : N M) := put v (hi (hi j))
def patch (s : Fn M) (j v : N M) := put v (later s j (free j v))

def OpenTest (s : Fn M) (j : N M) (a : Real M) := ∃ v, Fits a (patch s j v)
def Domain (s : Fn M) (a : Real M) := ∀ j, OpenTest s j a

theorem dreply (ds : Inside s) (a : Num A i) (b : Num A j) :
    Num A (fun z => reply s (i z) (j z)) :=
  (FnV.fixed ds).call ((a.lo.cp a.hi.lo).cp b)
theorem dlater (ds : Inside s) (a : Num A i) (b : Num A j) :
    Num A (fun z => later s (i z) (j z)) :=
  (a.hi.hi.put b).put (dreply ds a b).lo
theorem dpatch (ds : Inside s) (a : Num A i) (b : Num A j) :
    Num A (fun z => patch s (i z) (j z)) :=
  b.put (dlater ds a (b.put a.hi.hi))
theorem dDomain (ds : Inside s) (a : RV A x) : D A (fun z => Domain s (x z)) := by
  unfold Domain OpenTest
  apply D.allN; apply D.exN
  exact dfits a.up.up (dpatch ds (by fd) (by fd))

theorem open_test (s : Fn M) (j : N M) {a : Real M} (h : OpenTest s j a) :
    ∃ l, ∀ b, Agree a b l → OpenTest s j b := by
  obtain ⟨v,hv⟩ := h
  exact ⟨_,fun _ e => ⟨v,hv.transfer e (refl _)⟩⟩

theorem le_put (w t : N M) : lo t ≤ lo (put w t) := by
  rw [size_put,stop]
  split
  · exact refl _
  next h =>
    rcases total (lo t) (lo w) with a|a
    · exact ll a (.inr (next _))
    · exact (h a).elim

/-- Only the overlap of the two proposed prefixes needs to agree. -/
theorem follows_patch {a : Real M} {j v : N M} (old : Fits a (hi (hi j)))
    (hit : Fits a (patch s j v)) : Fits a (later s j (free j v)) := by
  let w := hi (hi j)
  let m := free j v
  let t := later s j m
  have hv : Fits a v := hit.restrict (prePut _ _)
  intro i hi
  change i < lo t at hi
  change bit a i = bool (look t i)
  have mid := prePut (put w m) (lo (reply s j m))
  by_cases iw : i < lo w
  · have pre : Pre w t := (prePut w m).trans mid
    exact (old i iw).trans (congrArg bool (pre.2 i iw))
  by_cases iv : i < lo v
  · have p : Pre v m := prePut _ _
    have im : i < lo (put w m) := tll (tll iv p.1) (le_put _ _)
    change bit a i = bool (look (put (put w m) (lo (reply s j m))) i)
    rw [← mid.2 i im,look_put im,ite_eq_right iw,← p.2 i iv]
    exact hv i iv
  · have r : i < lo (put v t) := tll hi (le_put _ _)
    have u : bit a i = bool (look (put v t) i) := hit i r
    rwa [look_put r,ite_eq_right iv] at u

def tower (s : Fn M) (v : N M) := iter v (patch s)

theorem towerStep (ds : Inside s) : Step (patch s) := fun d e => dpatch ds d e
theorem tower_chain (ds : Inside s) (v : N M) : Chain (tower s v) := by
  have e (i : N M) : tower s v (S i) = patch s i (tower s v i) :=
    iter_succ _ (towerStep ds) i
  refine ⟨?_,fun i => ?_,fun i => ?_⟩
  · apply graph_exists
    exact Num.iter (s:=fun _ => patch s) (Num.const v) (Num.norm (V.root M))
      (towerStep ds (Num.norm (V.last _).up) (Num.norm (V.last _)))
  · rw [e]; exact grow _ _
  · rw [e]; exact prePut _ _

theorem dense_domain (ds : Inside s) (v : N M) :
    ∃ a : Real M, Fits a v ∧ Domain s a := by
  have ch := tower_chain ds v
  have h : Inside (lim (tower s v)) := by
    obtain ⟨_,e⟩ := ch.internal.repr
    unfold lim; rw [e]; apply graph_exists; fpure
  let a := tape (lim (tower s v))
  have r (n) : Fits a (tower s v n) :=
    fun i hi => (h.bit_tape i).trans (congrArg bool (ch.readout hi))
  refine ⟨a,?_,fun j => ⟨tower s v j,?_⟩⟩
  · have e : tower s v 0 = v := iter_zero _ (towerStep ds)
    exact e ▸ r 0
  · have e : tower s v (S j) = patch s j (tower s v j) := iter_succ _ (towerStep ds) _
    exact e ▸ r (S j)

theorem dense_test (ds : Inside s) (j v : N M) :
    ∃ a : Real M, Fits a v ∧ OpenTest s j a := by
  obtain ⟨a,h,u⟩ := dense_domain ds v
  exact ⟨a,h,u j⟩

end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M}
variable {s : Fn M}

def First (P : N M → Prop) (r : N M) := P r ∧ ∀ i, i < r → ¬ P i
def least (P : N M → Prop) := pick (0 : N M) (First P)

theorem first_unique {P : N M → Prop} {a b : N M} (ha : First P a) (hb : First P b) :
    a = b := by
  rcases total a b with e|e
  · rcases e with e|e
    · exact e
    · exact (hb.2 _ e ha.1).elim
  · exact (ha.2 _ e hb.1).elim

theorem least_spec {P : N M → Prop}
    (d : D (base M) (fun w => P (asN M w))) (h : ∃ i, P i) :
    First P (least P) := by
  obtain ⟨T,u⟩ := sep M.omega d
  have e (i : N M) : M.mem i.v T ↔ P i := by rw [u,asN_v,and_iff_right i.ok]
  obtain ⟨i,hi⟩ := h
  have ne : T ≠ M.empty := fun eq => M.empty_spec _ (eq ▸ (e i).mpr hi)
  obtain ⟨w,hw,hm⟩ := M.foundation _ ne
  let r : N M := ⟨w,((u w).mp hw).1⟩
  have a : First P r := ⟨(e r).mp hw,fun j hj p => hm _ hj ((e j).mpr p)⟩
  rw [least,pick_spec a (fun _ f => first_unique f a)]
  exact a

/-- A successful certificate bounds its own use of input bits, so the
least certificate is locally constant, also for nonstandard indices. -/
def hit (s : Fn M) (a : Real M) (j r : N M) :=
  lo (patch s j (lo r)) ≤ r ∧ Fits a (patch s j (lo r))
def search (s : Fn M) (a : Real M) (j : N M) := least (hit s a j)
def play (s : Fn M) (a : Real M) (j : N M) := free j (lo (search s a j))

theorem dhit (ds : Inside s) (a : RV A x) (u : Num A i) (v : Num A j) :
    D A (fun z => hit s (x z) (i z) (j z)) :=
  ((dpatch ds u v.lo).lo.le v).and (dfits a (dpatch ds u v.lo))

theorem dsearch (ds : Inside s) (a : RV A x) (u : Num A i) :
    Num A (fun z => search s (x z) (i z)) := by
  apply Num.pick (r:=fun z => First (hit s (x z) (i z)))
  unfold First
  apply D.and
  · exact dhit ds a.up u.up (Num.norm (V.last _))
  apply D.allN; apply D.imp
  · fo
  exact (dhit ds a.up.up u.up.up (Num.norm (V.last _))).neg

theorem dplay (ds : Inside s) (a : RV A x) (u : Num A i) :
    Num A (fun z => play s (x z) (i z)) :=
  (dsearch ds a u).lo.put u.hi.hi

theorem search_spec (ds : Inside s) {a : Real M} (ha : Domain s a) (j : N M) :
    First (hit s a j) (search s a j) := by
  apply least_spec (dhit ds (RV.const a) (Num.const j) (Num.norm (V.root M)))
  obtain ⟨v,hv⟩ := ha j
  refine ⟨cp v (lo (patch s j v)),?_⟩
  rw [hit,lo_cp]
  exact ⟨cpR _ _,hv⟩

theorem search_local (ds : Inside s) {a b : Real M} (ha : Domain s a)
    {j l : N M} (le : search s a j ≤ l) (e : Agree a b l) :
    play s a j = play s b j := by
  have h := search_spec ds ha j
  have w : First (hit s b j) (search s a j) := by
    refine ⟨⟨h.1.1,h.1.2.transfer e (ll h.1.1 le)⟩,?_⟩
    intro r hr u
    have y : Agree b a l := fun i hi => (e i hi).symm
    exact h.2 _ hr ⟨u.1,u.2.transfer y (ll u.1 (ll (.inr hr) le))⟩
  have eq : search s b j = search s a j := pick_spec w (fun _ k => first_unique k w)
  unfold play; rw [eq]

def step (s : Fn M) (a : Real M) (n z : N M) :=
  let j := cp n z
  let p := play s a j
  cp (cp (lo z) (cp p (reply s j p))) (later s j p)
def state (s : Fn M) (a : Real M) := iter (cp 0 0) (step s a)
def addr (s : Fn M) (a : Real M) (n : N M) := cp n (state s a n)
def pMove (s : Fn M) (a : Real M) (n : N M) := play s a (addr s a n)
def qMove (s : Fn M) (a : Real M) (n : N M) := reply s (addr s a n) (pMove s a n)
def lift (s : Fn M) (a : Real M) := witness (qMove s a)

theorem dstep (ds : Inside s) (a : RV A x) (u : Num A i) (v : Num A j) :
    Num A (fun z => step s (x z) (i z) (j z)) := by
  have d := u.cp v
  have p := dplay ds a d
  exact (v.lo.cp (p.cp (dreply ds d p))).cp (dlater ds d p)

theorem dstate (ds : Inside s) (a : RV A x) (u : Num A i) :
    Num A (fun z => state s (x z) (i z)) :=
  Num.iter (s:=fun z => step s (x z)) (Num.const _) u
    (dstep ds a.up.up (Num.norm (V.last _).up) (Num.norm (V.last _)))
theorem dp (ds : Inside s) (a : RV A x) : FnV A (fun z => pMove s (x z)) := by
  have n := Num.norm (V.last A)
  exact dplay ds a.up (n.cp (dstate ds a.up n))
theorem dq (ds : Inside s) (a : RV A x) : FnV A (fun z => qMove s (x z)) := by
  have n := Num.norm (V.last A)
  exact dreply ds (n.cp (dstate ds a.up n)) (dp ds a)
theorem dlift (ds : Inside s) (a : RV A x) : RV A (fun z => lift s (x z)) :=
  (dq ds a).response.tape

end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M}
variable {s : Fn M}

theorem pIn (ds : Inside s) (a : Real M) : Inside (pMove s a) :=
  (dp ds (RV.const (A:=base M) a)).internal M.empty
theorem qIn (ds : Inside s) (a : Real M) : Inside (qMove s a) :=
  (dq ds (RV.const (A:=base M) a)).internal M.empty
theorem stateIn (ds : Inside s) (a : Real M) : Inside (state s a) :=
  graph_exists (dstate ds (RV.const a) (Num.norm (V.root _)))

theorem stepOK (ds : Inside s) (a : Real M) : Step (step s a) :=
  fun d e => dstep ds (RV.const a) d e
theorem start (ds : Inside s) (a : Real M) : state s a 0 = cp 0 0 :=
  iter_zero _ (stepOK ds a)
theorem advance (ds : Inside s) (a : Real M) (n : N M) :
    state s a (S n) = step s a n (state s a n) := iter_succ _ (stepOK ds a) _

theorem history_ok (ds : Inside s) (a : Real M) (n : N M) :
    history (pMove s a) (qMove s a) n = lo (state s a n) := by
  have u := (Computes.self (stateIn ds a)).left.1
  refine hist_calc (pIn ds a) (qIn ds a) u ?_ ?_ n
  · rw [start ds,lo_cp]
  · intro j; rw [advance ds,step]; simp only [lo_cp]; rfl

theorem word_ok (ds : Inside s) (a : Real M) (n : N M) :
    word (pMove s a) (qMove s a) n = hi (state s a n) := by
  have u := (Computes.self (stateIn ds a)).right.1
  refine word_calc (pIn ds a) (qIn ds a) u ?_ ?_ n
  · rw [start ds,hi_cp]
  · intro j; rw [advance ds,step]; simp only [later,hi_cp]; rfl

theorem strategy_ok (ds : Inside s) (a : Real M) (n : N M) :
    qMove s a n = s (cp (cp n (history (pMove s a) (qMove s a) n)) (pMove s a n)) := by
  rw [history_ok ds,qMove,reply,addr,lo_cp,hi_cp]

theorem prefix_ok (ds : Inside s) {a : Real M} (ha : Domain s a) (n : N M) :
    Fits a (hi (state s a n)) := by
  apply D.ind (r:=fun j => Fits a (hi (state s a j))) _ _ _ n
  · exact dfits (RV.const a) (dstate ds (RV.const a) (Num.norm (V.root _))).hi
  · rw [start ds,hi_cp]
    intro i hi
    rw [lo_zero] at hi
    exact (lt0 _ hi).elim
  intro j ih
  have m : Fits a (hi (hi (addr s a j))) := by rw [addr,hi_cp]; exact ih
  have t := (search_spec ds ha (addr s a j)).1.2
  rw [advance ds,step]; simp only [hi_cp]
  exact follows_patch m t

theorem input_ok (ds : Inside s) {a : Real M} (ha : Domain s a) :
    input (pMove s a) (qMove s a) = a := by
  apply Real.by_bit
  intro i
  have u := pIn ds a
  have v := qIn ds a
  have l := tll (next i) ((words u v).size (S i))
  rw [read_bit u v l,word_ok ds]
  rw [word_ok ds] at l
  exact (prefix_ok ds ha _ i l).symm

theorem lifted {J : M.obj} (win : Strategy J s) {a : Real M} (ha : Domain s a) :
    Rel J a (lift s a) := by
  have d := win.2 _ _ (pIn win.1 a) (qIn win.1 a) (strategy_ok win.1 a)
  rwa [input_ok win.1 ha] at d

theorem allReals {r : Γ → Real M → Prop}
    (d : D A.up (fun z => r z.1 (view M z.2))) : D A (fun z => ∀ a, r z a) :=
  (D.all (r:=fun a x => r a (view M x)) d).congr fun _ =>
    ⟨fun h a => by simpa only [view_eq] using h a.v,fun h _ => h _⟩

/-- A modulus for the entire output prefix and the exact joint state. -/
def Stable (s : Fn M) (a : Real M) (n l : N M) :=
  ∀ b, Agree a b l →
    state s a n = state s b n ∧ Agree (lift s a) (lift s b) n

theorem dstable (ds : Inside s) (a : RV A x) (u : Num A i) (v : Num A j) :
    D A (fun z => Stable s (x z) (i z) (j z)) := by
  unfold Stable
  apply allReals
  have b := RV.view (V.last A)
  exact (dagree a.up b v.up).imp (((dstate ds a.up u.up).eq (dstate ds b u.up)).and
    (dagree (dlift ds a.up) (dlift ds b) u.up))

theorem stable (ds : Inside s) {a : Real M} (ha : Domain s a) (n : N M) :
    ∃ l, Stable s a n l := by
  apply D.ind (r:=fun i => ∃ l, Stable s a i l) _ _ _ n
  · apply D.exN
    exact dstable ds (RV.const a) (Num.norm (V.root _).up) (Num.norm (V.last _))
  · exact ⟨0,fun b _ => ⟨(start ds a).trans (start ds b).symm,
      fun i hi => (lt0 i hi).elim⟩⟩
  intro i ih
  obtain ⟨l,hl⟩ := ih
  let r := search s a (addr s a i)
  refine ⟨plus l r,?_⟩
  intro b e
  obtain ⟨eq,u⟩ := hl b (fun j hj => e j (tll hj (leP _ _)))
  have d := search_local ds ha (j:=addr s a i) (leQ l r) e
  have z : addr s a i = addr s b i := congrArg (cp i) eq
  have p : pMove s a i = pMove s b i := by
    rw [pMove,pMove,← z,d]
  have q : qMove s a i = qMove s b i := by rw [qMove,qMove,p,z]
  constructor
  · rw [advance ds,advance ds]
    change cp (cp (lo (state s a i)) (cp (pMove s a i) (qMove s a i)))
          (later s (addr s a i) (pMove s a i)) =
      cp (cp (lo (state s b i)) (cp (pMove s b i) (qMove s b i)))
          (later s (addr s b i) (pMove s b i))
    rw [eq,p,q,z]
  · intro j hj
    rcases ltS.mp hj with rfl|k
    · unfold lift witness
      rw [((qIn ds a).response).bit_tape,((qIn ds b).response).bit_tape,response,response,q]
    · exact u j k

theorem continuous_on (ds : Inside s) {a : Real M} (ha : Domain s a) (n : N M) :
    ∃ l, ∀ b, Agree a b l → Agree (lift s a) (lift s b) n := by
  obtain ⟨l,h⟩ := stable ds ha n
  exact ⟨l,fun b e => (h b e).2⟩

end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M}
variable {s : Fn M}

/-- Single real code. Tag 0 enumerates cylinders for test j. Tag 1
enumerates cylinders forcing the value b of output coordinate i. -/
def label (s : Fn M) (i b w : N M) :=
  ∀ a : Real M, Fits a w → bit (lift s a) i = b
def record (s : Fn M) (n : N M) :=
  (lo n = 0 ∧ ∃ v, hi (hi n) = patch s (lo (hi n)) v) ∨
  (lo n = 1 ∧ label s (lo (hi n)) (lo (hi (hi n))) (hi (hi (hi n))))
def Codes (s : Fn M) (r : Real M) := ∀ n : N M, M.mem n.v r.v ↔ record s n

theorem dlabel (ds : Inside s) (u : Num A i) (v : Num A j) (t : Num A k) :
    D A (fun z => label s (i z) (j z) (k z)) := by
  unfold label
  apply allReals
  have a := RV.view (V.last A)
  exact (dfits a t.up).imp (((dlift ds a).bit.call u.up).eq v.up)

theorem code_exists (ds : Inside s) : ∃ r, Codes s r := by
  have d : D (base M) (fun z => record s (asN M z)) := by
    unfold record
    repeat' first | with_reducible apply dlabel ds | with_reducible apply dpatch ds | fo7
  obtain ⟨R,hR⟩ := sep M.omega d
  refine ⟨⟨R,fun z h => ((hR z).mp h).1⟩,fun n => ?_⟩
  change M.mem n.v R ↔ _
  rw [hR,asN_v,and_iff_right n.ok]

def TestAt (r : Real M) (j : N M) (a : Real M) :=
  ∃ w : N M, M.mem (cp 0 (cp j w)).v r.v ∧ Fits a w
def Gdelta (r a : Real M) := ∀ j, TestAt r j a
def OutputAt (r a : Real M) (i b : N M) :=
  ∃ w : N M, M.mem (cp 1 (cp i (cp b w))).v r.v ∧ Fits a w
def Decodes (r a b : Real M) := ∀ i, OutputAt r a i (bit b i)

theorem Codes.test {r : Real M} (c : Codes s r) (j : N M) (a : Real M) :
    TestAt r j a ↔ OpenTest s j a := by
  unfold TestAt
  have cc (n) := c n
  simp only [cc,record,lo_cp,hi_cp,Ne.symm nz,true_and,false_and,or_false]
  constructor
  · rintro ⟨w,⟨v,rfl⟩,h⟩
    exact ⟨v,h⟩
  · rintro ⟨v,h⟩
    exact ⟨_,⟨v,rfl⟩,h⟩

theorem Codes.domain {r : Real M} (c : Codes s r) (a : Real M) :
    Gdelta r a ↔ Domain s a := forall_congr' fun j => c.test j a

theorem Codes.out {r : Real M} (c : Codes s r) (ds : Inside s)
    {a : Real M} (ha : Domain s a) (i b : N M) :
    OutputAt r a i b ↔ bit (lift s a) i = b := by
  unfold OutputAt
  have cc (n) := c n
  simp only [cc,record,lo_cp,hi_cp,nz,true_and,false_and,false_or]
  constructor
  · rintro ⟨w,l,hw⟩
    exact l a hw
  · intro e
    obtain ⟨l,hl⟩ := continuous_on ds ha (S i)
    refine ⟨initial a l,?_,initialFits a l⟩
    intro x hx
    have d : Agree a x l := by
      intro j hj
      have le : j < lo (initial a l) := by rw [initial,lo_tab]; exact hj
      exact ((initialFits a l) j le).trans (hx j le).symm
    exact (hl x d i (next i)).symm.trans e

theorem Codes.exact {r : Real M} (c : Codes s r) (ds : Inside s)
    {a : Real M} (ha : Domain s a) (b : Real M) :
    Decodes r a b ↔ lift s a = b := by
  constructor
  · intro h
    exact Real.by_bit (fun i => (c.out ds ha i _).mp (h i))
  · rintro rfl i
    exact (c.out ds ha i _).mpr rfl

theorem domain_set (ds : Inside s) :
    ∃ D₀, ∀ z, M.mem z D₀ ↔ ∃ a : Real M, z = a.v ∧ Domain s a := by
  have d : D (base M) (fun z => ∃ a : Real M, z = a.v ∧ Domain s a) := by
    apply D.exR; apply D.and
    · fr
    exact dDomain ds (RV.view (V.last _))
  obtain ⟨R,hR⟩ := sep (M.power M.omega) d
  refine ⟨R,fun z => ?_⟩
  rw [hR]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨a,rfl,_⟩ := h
  exact (M.power_spec _ _).mpr a.sub

theorem function_set (ds : Inside s) :
    ∃ F, ∀ z, M.mem z F ↔ ∃ a : Real M, Domain s a ∧ z = M.ordered a.v (lift s a).v := by
  obtain ⟨D₀,hD⟩ := domain_set ds
  have f : V (base M) (fun z => M.ordered z (lift s (view M z)).v) :=
    (V.root _).ord (dlift ds (RV.view (V.root _))).v
  obtain ⟨F,hF⟩ := IU823FO.replace D₀ f
  refine ⟨F,fun z => ?_⟩
  rw [hF]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨a,rfl,ha⟩ := (hD w).mp hw
    exact ⟨a,ha,by rw [view_eq]⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.v,(hD _).mpr ⟨a,rfl,ha⟩,by rw [view_eq]⟩

/-- The domain, lift graph and real coding the open tests and output cylinders
are all objects of the one original model. -/
theorem internal_lift (ad : AD M) {B J : M.obj} (h : Bijection M B J) :
    ∃ (W : M.obj) (s : Fn M) (r : Real M) (D₀ F : M.obj),
      Payoff M J W ∧ Wins M W False ∧ Strategy J s ∧ Codes s r ∧
      (∀ z, M.mem z D₀ ↔ ∃ a : Real M, z = a.v ∧ Gdelta r a) ∧
      (∀ z, M.mem z F ↔ ∃ a : Real M, Gdelta r a ∧ z = M.ordered a.v (lift s a).v) ∧
      (∀ j a, TestAt r j a → ∃ l, ∀ b, Agree a b l → TestAt r j b) ∧
      (∀ v, ∃ a, Fits a v ∧ Gdelta r a) ∧
      (∀ a, Gdelta r a → ∀ b, Decodes r a b ↔ lift s a = b) ∧
      (∀ a, Gdelta r a → ∀ n, ∃ l, ∀ b, Agree a b l → Agree (lift s a) (lift s b) n) ∧
      (∀ a, Gdelta r a → Rel J a (lift s a) ∧ M.mem (cls (lift s a)) B) ∧
      ∀ a b, Gdelta r a → Gdelta r b → (Harm a b ↔ Harm (lift s a) (lift s b)) := by
  obtain ⟨W,hw,win,s,d⟩ := winning ad h
  obtain ⟨r,c⟩ := code_exists d.1
  obtain ⟨D₀,hD⟩ := domain_set d.1
  obtain ⟨F,hF⟩ := function_set d.1
  have p (a) (ha : Gdelta r a) := lifted d ((c.domain a).mp ha)
  refine ⟨W,s,r,D₀,F,hw,win,d,c,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z; simp only [c.domain,hD]
  · intro z; simp only [c.domain,hF]
  · intro j a ha
    obtain ⟨l,u⟩ := open_test _ _ ((c.test _ _).mp ha)
    exact ⟨l,fun b e => (c.test _ _).mpr (u b e)⟩
  · intro v; simp only [c.domain]; exact dense_domain d.1 v
  · exact fun a e => c.exact d.1 ((c.domain a).mp e)
  · exact fun a e => continuous_on d.1 ((c.domain a).mp e)
  · intro a e
    obtain ⟨z,hz,k⟩ := h.total a
    exact ⟨p a e,by rw [h.single _ _ _ (p a e) k]; exact hz⟩
  · exact fun a b e f => h.reduces (p a e) (p b f)

end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M}
variable {s : Fn M}

variable {a b c : Real M} {l m : N M}

theorem Agree.flip (h : Agree a b l) : Agree b a l := fun i hi => (h i hi).symm
theorem Agree.chain (h : Agree a b l) (k : Agree b c l) :
    Agree a c l := fun i hi => (h i hi).trans (k i hi)
theorem Agree.short (h : Agree a b l) (k : m ≤ l) : Agree a b m :=
  fun i hi => h i (tll hi k)
theorem Fits.compare {w : N M} (h : Fits a w) (k : Fits b w) :
    Agree a b (lo w) := fun i hi => (h i hi).trans (k i hi).symm

def padded (w : N M) : Real M := tape (fun j => if j < lo w then look w j else 0)
theorem paddedFits (w : N M) : Fits (padded w) w := by
  have h : Inside (fun j => if j < lo w then look w j else 0) := graph_exists (by fpure)
  intro i e
  rw [padded,h.bit_tape,ite_eq_left e]

theorem sample (a : Real M) (n : N M) : Agree a (padded (initial a n)) n := by
  have u := (initialFits a n).compare (paddedFits _)
  rwa [initial,lo_tab] at u

/-- Definability in the original pure membership syntax. -/
def Local (P : N M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {n : Γ → N M} {x : Γ → Real M},
    Num A n → RV A x → D A (fun z => P (n z) (x z))

def Persistent (P : N M → Real M → Prop) (w : N M) :=
  ∀ n, ∃ a, Fits a w ∧ P n a
def child (w j : N M) := put w (tab (S (lo w)) (fun _ => j))

theorem dchild (d : Num A i) (e : Num A j) : Num A (fun z => child (i z) (j z)) :=
  d.put (d.lo.s.tab (show FnV A (fun z _ => j z) from e.up))

theorem child_size (w j : N M) : lo (child w j) = S (lo w) := by
  rw [child,size_put,stop,lo_tab,ite_eq_left (next _)]
theorem child_bit {w : N M} (h : Fits a w) : Fits a (child w (bit a (lo w))) := by
  intro i hi
  have le := hi
  rw [child_size] at le
  unfold child
  rw [look_put hi]
  split
  next t => exact h i t
  next t =>
    have e := anti (ltS.mp le) ((total _ _).resolve_right t)
    rw [look_tab (a:=fun _ => bit a (lo w)) (graph_exists (by fd)) le,bit_bool,e]

variable {P : N M → Real M → Prop}
theorem dPersist (hp : Local P) (d : Num A i) :
    D A (fun z => Persistent P (i z)) := by
  unfold Persistent
  apply D.allN; apply D.exR
  have t := RV.view (V.last A.up)
  exact (dfits t d.up.up).and (hp (Num.norm (V.last A).up) t)

def branch (P : N M → Real M → Prop) (w : N M) :=
  if Persistent P (child w 0) then child w 0 else child w 1

theorem branch_good (down : ∀ {i j}, i ≤ j → ∀ a, P j a → P i a)
    {w : N M} (p : Persistent P w) : Persistent P (branch P w) := by
  unfold branch
  split
  · assumption
  next no =>
    have fail : ∃ n, ¬ ∃ a, Fits a (child w 0) ∧ P n a := by
      apply Classical.byContradiction; intro f
      exact no (fun n => Classical.byContradiction fun g => f ⟨n,g⟩)
    obtain ⟨n,hn⟩ := fail
    intro j
    obtain ⟨a,ha,k⟩ := p (plus n j)
    have u := child_bit ha
    by_cases h : M.mem (lo w).v a.v
    · rw [show bit a (lo w) = 1 from ite_eq_left h] at u
      exact ⟨a,u,down (leQ _ _) a k⟩
    rw [show bit a (lo w) = 0 from ite_eq_right h] at u
    exact (hn ⟨a,u,down (leP _ _) a k⟩).elim

def branches (P : N M → Real M → Prop) := iter 0 (fun _ w => branch P w)
theorem branchStep (hp : Local P) : Step (fun _ w => branch P w) :=
  fun _ h => Num.cond (dPersist hp (dchild h (Num.const _)))
    (dchild h (Num.const _)) (dchild h (Num.const _))
theorem branch_s (hp : Local P) (n : N M) :
    branches P (S n) = branch P (branches P n) := iter_succ _ (branchStep hp) _
theorem branchChain (hp : Local P) : Chain (branches P) := by
  refine ⟨?_,fun n => ?_,fun n => ?_⟩
  · apply graph_exists
    exact Num.iter (s:=fun _ _ w => branch P w) (Num.const _) (Num.norm (V.root M))
      (branchStep hp (Num.norm (V.last _).up) (Num.norm (V.last _)))
  · rw [branch_s hp,branch]; split <;> exact grow _ _
  · rw [branch_s hp,branch]; split <;> exact prePut _ _

/-- A model-internal point in the intersection of the closures of
decreasing, definable, nonempty sets of binary streams. -/
theorem cluster (hp : Local P) (down : ∀ {i j}, i ≤ j → ∀ a, P j a → P i a)
    (ne : ∀ n, ∃ a, P n a) :
    ∃ a, ∀ n l, ∃ b, Agree a b l ∧ P n b := by
  have c := branchChain hp
  have good (n) : Persistent P (branches P n) := by
    apply D.ind (r:=fun i => Persistent P (branches P i)) _ _ _ n
    · exact dPersist hp ((FnV.fixed c.internal).call (Num.norm (V.root _)))
    · rw [branches,iter_zero _ (branchStep hp)]
      intro j
      obtain ⟨a,h⟩ := ne j
      exact ⟨a,fun i hi => (lt0 i (lo_zero ▸ hi)).elim,h⟩
    · intro j h; rw [branch_s hp]; exact branch_good down h
  have u : Inside (lim (branches P)) := by
    obtain ⟨_,e⟩ := c.internal.repr
    unfold lim; rw [e]; apply graph_exists; fpure
  refine ⟨tape (lim (branches P)),fun n l => ?_⟩
  obtain ⟨b,hb,k⟩ := good l n
  have a : Fits (tape (lim (branches P))) (branches P l) :=
    fun i hi => (u.bit_tape i).trans (congrArg bool (c.readout hi))
  exact ⟨b,(a.compare hb).short (c.size l),k⟩

def MapCode (f : Real M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M},
    RV A x → RV A (fun z => f (x z))
def Continuous (f : Real M → Real M) :=
  ∀ a n, ∃ l, ∀ b, Agree a b l → Agree (f a) (f b) n

variable {f g : Real M → Real M}

theorem range_closed (df : MapCode f) (cf : Continuous f) (y : Real M)
    (h : ∀ n, ∃ b, Agree y (f b) n) : ∃ a, f a = y := by
  have d : Local (fun n b => Agree y (f b) n) :=
    fun v w => dagree (RV.const _) (df w) v
  obtain ⟨a,ha⟩ := cluster d (fun u _ p => p.short u) h
  refine ⟨a,Real.by_bit fun i => ?_⟩
  obtain ⟨l,hl⟩ := cf a (S i)
  obtain ⟨b,e,u⟩ := ha (S i) l
  exact ((hl b e).chain u.flip) i (next _)

/-- Quantification over arbitrary input reals in the containment question
reduces to finite words and finite output precision, on the same range. -/
theorem compact_test (df : MapCode f) (cf : Continuous f) (cg : Continuous g) :
    (∀ x, ∃ a, f a = g x) ↔ ∀ w n, ∃ v, Agree (g (padded w)) (f (padded v)) n := by
  constructor
  · intro h w n
    obtain ⟨a,e⟩ := h (padded w)
    obtain ⟨l,hl⟩ := cf a n
    rw [← e]
    exact ⟨initial a l,hl _ (sample a l)⟩
  · intro t x
    apply range_closed df cf
    intro n
    obtain ⟨l,hl⟩ := cg x n
    obtain ⟨v,hv⟩ := t (initial x l) n
    exact ⟨padded v,(hl _ (sample x l)).chain hv⟩

end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M}
variable {s : Fn M}

variable {f g : Real M → Real M}

def AtDepth (r : Real M) (j l : N M) (a : Real M) :=
  ∃ w, lo w ≤ l ∧ M.mem (cp 0 (cp j w)).v r.v ∧ Fits a w

theorem AtDepth.extend {r a b : Real M} {j l : N M} (p : AtDepth r j l a)
    (e : Agree a b l) : AtDepth r j l b := by
  obtain ⟨w,d,h,k⟩ := p
  exact ⟨w,d,h,k.transfer e d⟩

theorem dDepth (r : Real M) (t : N M) (u : Num A i) (a : RV A x) :
    D A (fun z => AtDepth r t (i z) (x z)) := by
  unfold AtDepth
  apply D.exN; apply D.and; · fd
  apply D.and; · fd
  exact dfits a.up (Num.norm (V.last _))

theorem uniform_depth (df : MapCode f) (cf : Continuous f) (r : Real M) (j : N M)
    (h : ∀ a, TestAt r j (f a)) : ∃ l, ∀ a, AtDepth r j l (f a) := by
  apply Classical.byContradiction
  intro no
  let P (n : N M) (a : Real M) := ¬ AtDepth r j n (f a)
  have d : Local P := fun i u => (dDepth r j i (df u)).neg
  have down {i k : N M} (e : i ≤ k) (a) (p : P k a) : P i a := by
    rintro ⟨w,h₁,h₂,h₃⟩
    exact p ⟨w,ll h₁ e,h₂,h₃⟩
  have ne (n : N M) : ∃ a, P n a := by
    apply Classical.byContradiction
    intro z
    exact no ⟨n,fun a => Classical.byContradiction fun p => z ⟨a,p⟩⟩
  obtain ⟨a,ha⟩ := cluster d down ne
  obtain ⟨w,k,t⟩ := h a
  obtain ⟨l,hl⟩ := cf a (lo w)
  obtain ⟨b,u,p⟩ := ha (lo w) l
  exact p ⟨w,refl _,k,t.transfer (hl b u) (refl _)⟩

theorem meet_test (df : MapCode f) (cf : Continuous f) (r : Real M) :
    (∀ x, Gdelta r (f x)) ↔ ∀ j, ∃ l, ∀ w, AtDepth r j l (f (padded w)) := by
  constructor
  · intro h j
    obtain ⟨l,d⟩ := uniform_depth df cf r j (fun a => h a j)
    exact ⟨l,fun w => d _⟩
  · intro d x j
    obtain ⟨l,h⟩ := d j
    obtain ⟨k,u⟩ := cf x l
    obtain ⟨w,_,e,p⟩ := (h (initial x k)).extend (u _ (sample x k)).flip
    exact ⟨w,e,p⟩

/-- The integer numerator of the harmonic distance on [l,n). -/
def band (a b : Real M) (l : N M) :=
  iter 0 (fun i z => plus (mul z (S i)) (if i < l then 0 else delta a b i))

theorem bandStep (a b : Real M) (l : N M) :
    Step (fun i z => plus (mul z (S i)) (if i < l then 0 else delta a b i)) :=
  fun h k => (dmul k h.s).add (Num.cond (h.lt (Num.const _)) (Num.const _)
    (ddelta (RV.const a) (RV.const b) h))

theorem dband (a : RV A x) (b : RV A y) (d : Num A i) (t : Num A j) :
    Num A (fun z => band (x z) (y z) (i z) (j z)) := by
  apply Num.iter (s:=fun z k v =>
    plus (mul v (S k)) (if k < i z then 0 else delta (x z) (y z) k)) (Num.const _) t
  apply Num.add
  · apply dmul <;> fd
  apply Num.cond
  · fd
  · exact Num.const _
  exact ddelta a.up.up b.up.up (by fd)

theorem band_same {a b c d : Real M} {n : N M}
    (h : Agree a c n) (k : Agree b d n) (l : N M) :
    band a b l n = band c d l n := by
  apply D.ind (r:=fun i => Agree a c i → Agree b d i → band a b l i = band c d l i)
    _ _ _ n h k
  · repeat' first | with_reducible apply dagree | with_reducible apply dband | fo7
  · intro _ _
    rw [band,band,iter_zero _ (bandStep a b l),iter_zero _ (bandStep c d l)]
  intro i ih u v
  have e := ih (u.short (.inr (next _))) (v.short (.inr (next _)))
  unfold band at *
  rw [iter_succ _ (bandStep a b l),iter_succ _ (bandStep c d l),e]
  unfold delta
  rw [u i (next _),v i (next _)]

def pow2 (n : N M) := iter 1 (fun _ v => plus v v) n

/-- |D - 1_{x n ≠ y n}/(n+1)| < 2^(-(n+2)) after clearing
the positive denominator (n+1) * (m (n+1))! * 2^(n+2). -/
def Accuracy (m : Fn M) (n : N M) (x y a b : Real M) :=
  let r := m (S n)
  let v := mul (mul (band a b (m n) r) (S n)) (pow2 (S (S n)))
  let t := if bit x n = bit y n then 0 else mul (fac r) (pow2 (S (S n)))
  let e := mul (fac r) (S n)
  v < plus t e ∧ t < plus v e

def Prefix (m : Fn M) (f : Real M → Real M) :=
  ∀ n a b, Agree a b n → Agree (f a) (f b) (m n)

theorem distance_test (m : Fn M) (hf : Prefix m f) :
    (∀ n a b, Accuracy m n a b (f a) (f b)) ↔
      ∀ n v w, Accuracy m n (padded v) (padded w) (f (padded v)) (f (padded w)) := by
  constructor
  · exact fun h n v w => h n _ _
  intro d n a b
  have h := sample a (S n)
  have k := sample b (S n)
  simp only [Accuracy]
  rw [band_same (hf _ _ _ h) (hf _ _ _ k) (m n),h n (next _),k n (next _)]
  exact d _ _ _

def liftedMap (s : Fn M) (p : Real M → Real M) := fun a => lift s (p a)

theorem lift_map (ds : Inside s) (dp : MapCode f) : MapCode (liftedMap s f) :=
  fun h => dlift ds (dp h)
theorem lift_cont (ds : Inside s) (cf : Continuous f)
    (hf : ∀ a, Domain s (f a)) : Continuous (liftedMap s f) := by
  intro a n
  obtain ⟨l,hl⟩ := continuous_on ds (hf a) n
  obtain ⟨k,hk⟩ := cf a l
  exact ⟨k,fun b u => hl _ (hk b u)⟩

/-- Transfer of the three compact requirements using only finite words.
No change of compact range and no quantification over external streams. -/
theorem compact_requirements {r : Real M} (ds : Inside s) (c : Codes s r)
    (df : MapCode f) (cf : Continuous f) (m : Fn M) (grow : ∀ n, n ≤ m n) (hg : Prefix m g) :
    ((∀ x, Domain s (f x)) ∧ (∀ x, ∃ a, lift s (f a) = g x) ∧
      ∀ n a b, Accuracy m n a b (g a) (g b)) ↔
    ((∀ j, ∃ l, ∀ w, AtDepth r j l (f (padded w))) ∧
      (∀ w n, ∃ v, Agree (g (padded w)) (lift s (f (padded v))) n) ∧
      ∀ n v w, Accuracy m n (padded v) (padded w) (g (padded v)) (g (padded w))) := by
  have cg : Continuous g := by
    intro a n
    exact ⟨n,fun b e => (hg _ _ _ e).short (grow _)⟩
  have dom : (∀ x, Domain s (f x)) ↔ ∀ j, ∃ l, ∀ w, AtDepth r j l (f (padded w)) := by
    rw [← meet_test df cf r]
    exact forall_congr' fun _ => (c.domain _).symm
  constructor
  · rintro ⟨h,l,b⟩
    exact ⟨dom.mp h,(compact_test (lift_map ds df) (lift_cont ds cf h) cg).mp l,
      (distance_test m hg).mp b⟩
  · rintro ⟨h,l,b⟩
    exact ⟨dom.mpr h,(compact_test (lift_map ds df) (lift_cont ds cf (dom.mpr h)) cg).mpr l,
      (distance_test m hg).mpr b⟩

end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M}
variable {s : Fn M}

def Finitary (P : N M → N M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {n l : Γ → N M} {x : Γ → Real M},
    Num A n → Num A l → RV A x → D A (fun z => P (n z) (l z) (x z))

def Uses (P : N M → N M → Real M → Prop) :=
  ∀ {n l a b}, P n l a → Agree a b (ev (ev l)) → P n l b

def Cert (P : N M → N M → Real M → Prop) (n w : N M) :=
  ∃ l, ev (ev l) ≤ lo w ∧ P n l (padded w)
def Branch (P : N M → N M → Real M → Prop) :=
  ∃ u : Fn M, Chain u ∧ ∀ n, Cert P n (u n)
def Path (P : N M → N M → Real M → Prop) :=
  ∃ a, ∀ n, ∃ l, P n l a

theorem dpadded (u : Num A i) : RV A (fun z => padded (i z)) := by
  apply FnV.tape; unfold FnV; fpure

theorem dinit (a : RV A x) (u : Num A i) :
    Num A (fun z => initial (x z) (i z)) := u.tab a.bit

variable {P : N M → N M → Real M → Prop}

theorem dcert (p : Finitary P) (u : Num A i) (v : Num A j) :
    D A (fun z => Cert P (i z) (j z)) := by
  unfold Cert ev
  apply D.exN; apply D.and
  · fd
  exact p u.up (Num.norm (V.last _)) (dpadded v.up)

theorem cert_code (p : Finitary P) :
    ∃ t : Real M, ∀ n w : N M, M.mem (cp n w).v t.v ↔ Cert P n w := by
  have a := Num.norm (V.root M)
  obtain ⟨T,h⟩ := sep M.omega (dcert p a.lo a.hi)
  refine ⟨⟨T,fun z k => ((h z).mp k).1⟩,fun n w => ?_⟩
  change M.mem (cp n w).v T ↔ _
  rw [h,asN_v,lo_cp,hi_cp,and_iff_right (cp n w).ok]

def needed (P : N M → N M → Real M → Prop) (a : Real M) (n : N M) :=
  least (fun l => P n l a)
theorem dneeded (p : Finitary P) (a : Real M) (u : Num A i) :
    Num A (fun z => needed P a (i z)) := by
  apply Num.pick (r:=fun z => First (fun l => P (i z) l a))
  unfold First; apply D.and
  · exact p u.up (Num.norm (V.last _)) (RV.const _)
  apply D.allN; apply D.imp; · fd
  exact (p u.up.up (Num.norm (V.last _)) (RV.const _)).neg

def bump (P : N M → N M → Real M → Prop) (a : Real M) (n l : N M) :=
  S (plus l (ev (ev (needed P a n))))
def lengths (P : N M → N M → Real M → Prop) (a : Real M) := iter 0 (bump P a)

theorem bump_step (p : Finitary P) (a : Real M) : Step (bump P a) := by
  intro Γ A i j u v
  have d := dneeded p a u
  exact (v.add ((d.add d).add (d.add d))).s
theorem lengths_in (p : Finitary P) (a : Real M) : Inside (lengths P a) := by
  apply graph_exists
  exact Num.iter (s:=fun _ => bump P a) (Num.const _) (Num.norm (V.root M))
    (bump_step p a (Num.norm (V.last _).up) (Num.norm (V.last _)))
theorem lengths_s (p : Finitary P) (a : Real M) (n : N M) :
    lengths P a (S n) = bump P a n (lengths P a n) := iter_succ _ (bump_step p a) _

/-- In the model, failure of an intersection of open tests to be empty
is equivalent to an internal branch. All lengths and searches are in M. -/
theorem path_iff (p : Finitary P) (u : Uses P) : Path P ↔ Branch P := by
  constructor
  · rintro ⟨a,ha⟩
    let w (n : N M) := initial a (lengths P a (S n))
    have size (n) : lo (w n) = lengths P a (S n) := lo_tab _ _
    have more (i) : lo (w i) < lo (w (S i)) := by
      rw [size,size,lengths_s p a (S i),bump]
      exact ltS.mpr (leP _ _)
    have dw : Inside w := graph_exists (dinit (RV.const a)
      ((FnV.fixed (lengths_in p a)).call (Num.norm (V.root M)).s))
    refine ⟨w,⟨dw,more,fun i => ⟨.inr (more i),?_⟩⟩,?_⟩
    · intro j e
      have t := trans e (more i)
      rw [size] at e t
      exact (look_tab (bitIn a) e).trans (look_tab (bitIn a) t).symm
    · intro n
      have h : P n (needed P a n) a :=
        (least_spec (P:=fun l => P n l a) (p (Num.const n) (Num.norm (V.root M))
          (RV.const a)) (ha n)).1
      have le : ev (ev (needed P a n)) ≤ lo (w n) := by
        rw [size,lengths_s p,bump]
        exact ll (leQ _ _) (.inr (next _))
      exact ⟨_,le,u h (((initialFits a _).compare (paddedFits _)).short le)⟩
  · rintro ⟨w,ch,h⟩
    have d : Inside (lim w) := by
      obtain ⟨_,e⟩ := ch.internal.repr
      unfold lim; rw [e]; apply graph_exists; fpure
    refine ⟨tape (lim w),fun n => ?_⟩
    have f : Fits (tape (lim w)) (w n) :=
      fun i hi => (d.bit_tape _).trans (congrArg bool (ch.readout hi))
    obtain ⟨l,h₁,h₂⟩ := h n
    exact ⟨l,u h₂ (((paddedFits _).compare f).short h₁)⟩

def Guard (P : N M → N M → Real M → Prop) (n w : N M) :=
  ∀ i, i ≤ n → Cert P i w
theorem guardOn (u : Uses P) {w : Fn M} (ch : Chain w) (h : ∀ n, Cert P n (w n))
    (n : N M) : Guard P n (w n) := by
  intro i e
  obtain ⟨l,k,v⟩ := h i
  have r := ch.mono e
  exact ⟨l,ll k r.1,u v (((paddedFits _).compare ((paddedFits _).restrict r)).short k)⟩

/-- A membership-valued ranking in the model rules out every internal
descending branch, irrespective of external well-foundedness. -/
def Ranked (P : N M → N M → Real M → Prop) (R : M.obj) :=
  ∀ n w v, Guard P (S n) v → Pre w v → lo w < lo v →
    M.mem (read M R (cp (S n) v).v) (read M R (cp n w).v)

theorem ranked_empty (p : Finitary P) (u : Uses P) {R : M.obj} (h : Ranked P R) :
    ¬ Path P := by
  intro bad
  obtain ⟨w,ch,t⟩ := (path_iff p u).mp bad
  let f (n : N M) := read M R (cp n (w n)).v
  have a := Num.norm (V.root M)
  have d : V (base M) (fun z => f (asN M z)) :=
    (V.const R).rd (a.cp ((FnV.fixed ch.internal).call a)).v
  obtain ⟨T,H⟩ := IU823FO.replace M.omega d
  have mem (n : N M) : M.mem (f n) T :=
    (H _).mpr ⟨n.v,n.ok,by rw [asN_v]⟩
  obtain ⟨b,hb,no⟩ := M.foundation T (fun e => M.empty_spec _ (e ▸ mem 0))
  obtain ⟨z,_,rfl⟩ := (H b).mp hb
  let n := asN M z
  exact no _ (h n _ _ (guardOn (P:=P) (w:=w) u ch t (S n)) (ch.pre n) (ch.more n)) (mem (S n))

end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M}
variable {s : Fn M}

def left (a : Real M) := tape (fun i => bit a (ev i))
def right (a : Real M) := tape (fun i => bit a (S (ev i)))
theorem dleft (a : RV A x) : RV A (fun z => left (x z)) := by
  apply FnV.tape
  have u := Num.norm (V.last A)
  exact a.bit.up.call (u.add u)
theorem dright (a : RV A x) : RV A (fun z => right (x z)) := by
  apply FnV.tape
  have u := Num.norm (V.last A)
  exact a.bit.up.call (u.add u).s
theorem left_bit (a : Real M) (n : N M) : bit (left a) n = bit a (ev n) := by
  have d : Inside (fun i => bit a (ev i)) := by
    apply graph_exists
    have u := Num.norm (V.root M)
    exact (FnV.fixed (bitIn a)).call (u.add u)
  exact (d.bit_tape _).trans (bit_bool _ _)
theorem right_bit (a : Real M) (n : N M) : bit (right a) n = bit a (S (ev n)) := by
  have d : Inside (fun i => bit a (S (ev i))) := by
    apply graph_exists
    have u := Num.norm (V.root M)
    exact (FnV.fixed (bitIn a)).call (u.add u).s
  exact (d.bit_tape _).trans (bit_bool _ _)
theorem left_join (a b : Real M) : left (join a b) = a :=
  Real.by_bit fun i => (left_bit _ _).trans ((join_spec a b i).1)
theorem right_join (a b : Real M) : right (join a b) = b :=
  Real.by_bit fun i => (right_bit _ _).trans ((join_spec a b i).2)

variable {a b c d : Real M} {n l : N M}
theorem Agree.left (e : Agree a b (ev n)) : Agree (left a) (left b) n := by
  intro i hi
  rw [left_bit,left_bit,e _ (trans (next _) (evlt hi))]
theorem Agree.right (e : Agree a b (ev n)) : Agree (right a) (right b) n := by
  intro i hi
  rw [right_bit,right_bit,e _ (evlt hi)]

def ReadAt (r : Real M) (n l : N M) (a c : Real M) :=
  AtDepth r n l a ∧
    ∃ w, lo w ≤ l ∧ M.mem (cp 1 (cp n (cp (bit c n) w))).v r.v ∧ Fits a w

theorem dread (r : Real M) (u : Num A i) (v : Num A j) (a : RV A x) (c : RV A y) :
    D A (fun z => ReadAt r (i z) (j z) (x z) (y z)) := by
  unfold ReadAt AtDepth
  apply D.and
  · apply D.exN; apply D.and; · fd
    apply D.and; · fd
    exact dfits a.up (Num.norm (V.last _))
  apply D.exN; apply D.and; · fd
  apply D.and
  · exact ((Num.const 1).cp
      (u.up.cp ((c.bit.call u).up.cp (Num.norm (V.last _))))).v.mem (V.const r.v)
  exact dfits a.up (Num.norm (V.last _))

theorem ReadAt.weaken {r : Real M} (h : ReadAt r n l a c) {k : N M} (e : l ≤ k) :
    ReadAt r n k a c := by
  obtain ⟨⟨w,u,p,q⟩,t,v,f,g⟩ := h
  exact ⟨⟨w,ll u e,p,q⟩,t,ll v e,f,g⟩

theorem ReadAt.move {r : Real M} (h : ReadAt r n l a c)
    (e : Agree a b l) (u : Agree c d l) (nl : n < l) : ReadAt r n l b d := by
  obtain ⟨t,w,h₁,h₂,h₃⟩ := h
  refine ⟨t.extend e,w,h₁,?_,h₃.transfer e h₁⟩
  rwa [← u n nl]

theorem read_iff (r a b : Real M) :
    (∀ n, ∃ l, ReadAt r n l a b) ↔ Gdelta r a ∧ Decodes r a b := by
  constructor
  · intro h
    constructor
    · intro n
      obtain ⟨_,⟨w,_,u,v⟩,_⟩ := h n
      exact ⟨w,u,v⟩
    · intro n
      obtain ⟨_,_,w,_,u,v⟩ := h n
      exact ⟨w,u,v⟩
  · rintro ⟨d,h⟩ n
    obtain ⟨w,u,v⟩ := d n
    obtain ⟨t,y,z⟩ := h n
    exact ⟨plus (lo w) (lo t),⟨w,leP _ _,u,v⟩,t,leQ _ _,y,z⟩

theorem num_same (u : Agree a b n) (v : Agree c d n) : num a c n = num b d n := by
  apply D.ind (r:=fun i => Agree a b i → Agree c d i → num a c i = num b d i) _ _ _ n u v
  · repeat' first | with_reducible apply dagree | with_reducible apply dnum | fo7
  · intro _ _; rw [num0,num0]
  intro j ih e t
  rw [numS,numS,ih (e.short (.inr (next _))) (t.short (.inr (next _)))]
  unfold delta
  rw [e _ (next _), t _ (next _)]

/-- The two polarities interchange the bounded and divergent pairs. -/
def Check (r : Real M) (rev : Bool) (K n l : N M) (a b c d : Real M) :=
  n < l ∧ ReadAt r n l a c ∧ ReadAt r n l b d ∧
  num (if rev then c else a) (if rev then d else b) n ≤ mul K (fac n) ∧
  ∃ k, k ≤ l ∧ ¬ num (if rev then a else c) (if rev then b else d) k ≤ mul n (fac k)
def Failure (r : Real M) (rev : Bool) (K n l : N M) (z : Real M) :=
  Check r rev K n l (left (left z)) (right (left z)) (left (right z)) (right (right z))

theorem finitary (r : Real M) (rev : Bool) (K : N M) : Finitary (Failure r rev K) := by
  intro Γ A n l z u v e
  have a := dleft (dleft e)
  have b := dright (dleft e)
  have c := dleft (dright e)
  have d := dright (dright e)
  unfold Failure Check
  apply D.and (u.lt v)
  apply D.and (dread r u v a c)
  apply D.and (dread r u v b d)
  have bound {x y : Γ → Real M} (p : RV A x) (q : RV A y) :=
    (dnum p q u).le (dmul (Num.const K) (dfac u))
  have unb {x y : Γ → Real M} (p : RV A x) (q : RV A y) :
      D A (fun z => ∃ k, k ≤ l z ∧ ¬ num (x z) (y z) k ≤ mul (n z) (fac k)) := by
    apply D.exN
    have w := Num.norm (V.last A)
    exact (w.le v.up).and (((dnum p.up q.up w).le (dmul u.up (dfac w))).neg)
  cases rev
  · exact (bound a b).and (unb c d)
  · exact (bound c d).and (unb a b)

theorem finite_use (r : Real M) (rev : Bool) (K : N M) : Uses (Failure r rev K) := by
  intro n l z y h eq
  have a := eq.left.left
  have b := eq.left.right
  have c := eq.right.left
  have d := eq.right.right
  obtain ⟨nl,t,u,p,k,kl,q⟩ := h
  refine ⟨nl,t.move a c nl,u.move b d nl,?_,k,kl,?_⟩
  · cases rev
    · exact (num_same (a.short (.inr nl)) (b.short (.inr nl))) ▸ p
    · exact (num_same (c.short (.inr nl)) (d.short (.inr nl))) ▸ p
  · cases rev
    · exact (num_same (c.short kl) (d.short kl)) ▸ q
    · exact (num_same (a.short kl) (b.short kl)) ▸ q

end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M}
variable {s : Fn M}

def Counter (r : Real M) (rev : Bool) :=
  ∃ a b c d, Gdelta r a ∧ Decodes r a c ∧ Gdelta r b ∧ Decodes r b d ∧
    Harm (if rev then c else a) (if rev then d else b) ∧
    ¬ Harm (if rev then a else c) (if rev then b else d)

theorem counter_iff (r : Real M) (rev : Bool) :
    Counter r rev ↔ ∃ K, Branch (Failure r rev K) := by
  constructor
  · rintro ⟨a,b,c,d,ha,hc,hb,hd,⟨K,hK⟩,bad⟩
    refine ⟨K,(path_iff (finitary _ _ _) (finite_use _ _ _)).mp ?_⟩
    refine ⟨join (join a b) (join c d),fun n => ?_⟩
    obtain ⟨l,u⟩ := (read_iff _ _ _).mpr ⟨ha,hc⟩ n
    obtain ⟨m,v⟩ := (read_iff _ _ _).mpr ⟨hb,hd⟩ n
    have ex : ∃ k, ¬ num (if rev then a else c) (if rev then b else d) k ≤ mul n (fac k) := by
      apply Classical.byContradiction
      intro h
      exact bad ⟨n,fun k => Classical.byContradiction fun e => h ⟨k,e⟩⟩
    obtain ⟨k,hk⟩ := ex
    refine ⟨plus (plus l m) (plus k (S n)),?_⟩
    simp only [Failure,left_join,right_join]
    exact ⟨Sle.mp (ll (leQ _ _) (leQ _ _)),u.weaken (ll (leP _ _) (leP _ _)),
      v.weaken (ll (leQ _ _) (leP _ _)),hK _,k,ll (leP _ _) (leQ _ _),hk⟩
  · rintro ⟨K,branch⟩
    obtain ⟨z,h⟩ := (path_iff (finitary _ _ _) (finite_use _ _ _)).mpr branch
    have a := (read_iff r (left (left z)) (left (right z))).mp
      (fun n => by obtain ⟨l,p⟩ := h n; exact ⟨l,p.2.1⟩)
    have b := (read_iff r (right (left z)) (right (right z))).mp
      (fun n => by obtain ⟨l,p⟩ := h n; exact ⟨l,p.2.2.1⟩)
    refine ⟨_,_,_,_,a.1,a.2,b.1,b.2,⟨K,?_⟩,?_⟩
    · intro n; obtain ⟨_,p⟩ := h n; exact p.2.2.2.1
    · rintro ⟨n,u⟩
      obtain ⟨_,_,_,_,_,k,_,no⟩ := h n
      exact no (u k)

def Sound (r : Real M) :=
  ∀ a b c d, Gdelta r a → Decodes r a c → Gdelta r b → Decodes r b d →
    (Harm a b ↔ Harm c d)

/-- Two-polarity emptiness on actual internal streams, with each branch
itself required to have a graph in the model. -/
theorem reduction_iff (r : Real M) :
    Sound r ↔ ∀ (rev : Bool) (K : N M), ¬ Branch (Failure r rev K) := by
  constructor
  · intro sound rev K h
    obtain ⟨a,b,c,d,ha,hc,hb,hd,e,u⟩ := (counter_iff r rev).mpr ⟨K,h⟩
    have p := sound a b c d ha hc hb hd
    cases rev
    · exact u (p.mp e)
    · exact u (p.mpr e)
  · intro clean a b c d ha hc hb hd
    have no (rev : Bool) : ¬ Counter r rev := fun h => by
      obtain ⟨K,hK⟩ := (counter_iff _ _).mp h
      exact clean rev K hK
    exact ⟨fun e => Classical.byContradiction fun u =>
      no false ⟨a,b,c,d,ha,hc,hb,hd,e,u⟩,fun e => Classical.byContradiction fun u =>
      no true ⟨a,b,c,d,ha,hc,hb,hd,e,u⟩⟩

theorem sound_of_rankings (r : Real M)
    (h : ∀ (rev : Bool) (K : N M), ∃ R, Ranked (Failure r rev K) R) :
    Sound r := by
  apply (reduction_iff r).mpr
  intro rev K bad
  obtain ⟨R,hr⟩ := h rev K
  exact ranked_empty (finitary _ _ _) (finite_use _ _ _) hr
    ((path_iff (finitary _ _ _) (finite_use _ _ _)).mpr bad)

theorem full_lift_tests (ad : AD M) {B : M.obj} (h : Full M B) :
    ∃ (J : M.obj) (s : Fn M) (r : Real M),
      Bijection M B J ∧ Strategy J s ∧ Codes s r ∧
      (∀ a, Gdelta r a → Rel J a (lift s a) ∧ M.mem (cls (lift s a)) B) ∧
      (∀ v, ∃ a, Fits a v ∧ Gdelta r a) ∧
      (∀ a, Gdelta r a → ∀ n, ∃ l, ∀ b, Agree a b l → Agree (lift s a) (lift s b) n) ∧
      Sound r ∧ ∀ (rev : Bool) (K : N M), ¬ Branch (Failure r rev K) ∧
        ∃ t : Real M, ∀ n w : N M, M.mem (cp n w).v t.v ↔ Cert (Failure r rev K) n w := by
  obtain ⟨J,hJ⟩ := h
  obtain ⟨_,s,r,_,_,_,_,ds,c,_,_,_,dense,dec,ct,hits,red⟩ := internal_lift ad hJ
  have u : Sound r := by
    intro a b x y ha hx hb hy
    rw [← (dec _ ha _).mp hx,← (dec _ hb _).mp hy]
    exact red _ _ ha hb
  exact ⟨J,s,r,hJ,ds,c,hits,dense,ct,u,
    fun rev K => ⟨(reduction_iff r).mp u rev K,cert_code (finitary _ _ _)⟩⟩

end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M}
variable {s : Fn M}

variable {P : N M → N M → Real M → Prop}

def Edge (P : N M → N M → Real M → Prop) (t r : N M) :=
  lo t = S (lo r) ∧ Guard P (lo t) (hi t) ∧ Pre (hi r) (hi t) ∧ lo (hi r) < lo (hi t)

def Predicate (Q : N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M}, Num A i → D A (fun z => Q (i z))

theorem dedge (p : Finitary P) (a : Num A i) (b : Num A j) :
    D A (fun z => Edge P (i z) (j z)) := by
  unfold Edge Guard
  repeat' first | with_reducible apply dcert p | fo7

/-- If a nonempty definable collection of nodes has no terminal point,
internal recursion produces a chain of certified prefixes. -/
theorem minimum_node (p : Finitary P) (clear : ¬ Branch P)
    {Q : N M → Prop} (d : Predicate Q) (ex : ∃ j, Q j) :
    ∃ i, Q i ∧ ∀ j, Edge P j i → ¬ Q j := by
  apply Classical.byContradiction
  intro no
  let R (i j : N M) := Q j ∧ Edge P j i
  let go (i : N M) := least (R i)
  have dg {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} (e : Num A i) :
      Num A (fun z => go (i z)) := by
    apply Num.pick (r:=fun z => First (R (i z)))
    unfold First R
    have u := Num.norm (V.last A)
    have v := Num.norm (V.last A.up)
    exact ((d u).and (dedge p u e.up)).and
      (D.allN (r:=fun (a : Γ × M.obj) k => k < asN M a.2 → ¬ R (i a.1) k)
        ((v.lt u.up).imp ((d v).and (dedge p v e.up.up)).neg))
  have ok (i) (h : Q i) : Q (go i) ∧ Edge P (go i) i := by
    have t : ∃ j, R i j := by
      apply Classical.byContradiction
      exact fun u => no ⟨i,h,fun j k v => u ⟨j,v,k⟩⟩
    have a := Num.norm (V.root M)
    exact (least_spec (P:=R i) ((d a).and (dedge p a (Num.const i))) t).1
  obtain ⟨z,hz⟩ := ex
  let r := iter z (fun _ i => go i)
  have ds : Step (fun _ i => go i) := fun _ h => dg h
  have dr : Inside r := graph_exists (Num.iter (s:=fun _ _ i => go i)
    (Num.const z) (Num.norm (V.root M)) (dg (Num.norm (V.last _))))
  have es (n) : r (S n) = go (r n) := iter_succ _ ds _
  have inv (n) : Q (r n) ∧ n ≤ lo (r n) := by
    apply D.ind (r:=fun n => Q (r n) ∧ n ≤ lo (r n)) _ _ _ n
    · have a := Num.norm (V.root M)
      have b := (FnV.fixed dr).call a
      exact (d b).and (a.le b.lo)
    · have e : r 0 = z := iter_zero _ ds
      rw [e]; exact ⟨hz,zle _⟩
    intro i h
    have v := ok _ h.1
    rw [es,v.2.1]
    exact ⟨v.1,monoS h.2⟩
  have edge (i) : Edge P (r (S i)) (r i) := by rw [es]; exact (ok _ (inv i).1).2
  let w (i) := hi (r (S i))
  have dw : Inside w := graph_exists
    (((FnV.fixed dr).call (Num.norm (V.root M)).s).hi)
  exact clear ⟨w,⟨dw,fun i => (edge (S i)).2.2.2,fun i => (edge (S i)).2.2.1⟩,
    fun i => (edge i).2.1 i (ll (.inr (next _)) (inv (S i)).2)⟩

end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M}
variable {s : Fn M}

variable {P : N M → N M → Real M → Prop} {D₀ F D₁ G : M.obj}

def Solves (P : N M → N M → Real M → Prop) (D₀ F : M.obj) :=
  ∀ i : N M, M.mem i.v D₀ →
    (∀ j, Edge P j i → M.mem j.v D₀) ∧
    ∀ x, M.mem x (read M F i.v) ↔ ∃ j, Edge P j i ∧ x = read M F j.v

def Done (P : N M → N M → Real M → Prop) (i : N M) :=
  ∃ D₀ F, Solves P D₀ F ∧ M.mem i.v D₀
def HasRank (P : N M → N M → Real M → Prop) (i : N M) (x : M.obj) :=
  ∃ D₀ F, Solves P D₀ F ∧ M.mem i.v D₀ ∧ x = read M F i.v
def value (P : N M → N M → Real M → Prop) (i : N M) :=
  pick M.empty (HasRank P i)

theorem dSolves (p : Finitary P) {f g : Γ → M.obj} (u : V A f) (v : V A g) :
    D A (fun z => Solves P (f z) (g z)) := by
  unfold Solves
  repeat' first | with_reducible apply dedge p | fo7

theorem ddone (p : Finitary P) (a : Num A i) : D A (fun z => Done P (i z)) := by
  unfold Done
  repeat' first | with_reducible apply dSolves p | fo7

theorem dvalue (p : Finitary P) (a : Num A i) : V A (fun z => value P (i z)) := by
  apply V.pick (r:=fun z => HasRank P (i z)) (V.const _)
  unfold HasRank
  repeat' first | with_reducible apply dSolves p | fo7

theorem agree_rank (p : Finitary P) (clear : ¬ Branch P)
    (h : Solves P D₀ F) (k : Solves P D₁ G)
    (n : N M) (a : M.mem n.v D₀) (b : M.mem n.v D₁) :
    read M F n.v = read M G n.v := by
  apply Classical.byContradiction; intro t
  let Q (i : N M) := M.mem i.v D₀ ∧ M.mem i.v D₁ ∧ read M F i.v ≠ read M G i.v
  have d : Predicate Q := by
    intro Δ B j u
    exact (u.v.mem (V.const _)).and ((u.v.mem (V.const _)).and
      (D.notEq (((V.const F).rd u.v).eq ((V.const G).rd u.v))))
  obtain ⟨i,⟨hi,ki,ne⟩,stop⟩ := minimum_node p clear (Q:=Q) d ⟨n,a,b,t⟩
  have e (j) (edge : Edge P j i) : read M F j.v = read M G j.v :=
    Classical.byContradiction fun u => stop j edge ⟨(h i hi).1 j edge,(k i ki).1 j edge,u⟩
  apply ne
  apply M.ext
  intro x
  rw [(h i hi).2,(k i ki).2]
  exact ⟨fun ⟨j,z,u⟩ => ⟨j,z,u.trans (e j z)⟩,fun ⟨j,z,u⟩ => ⟨j,z,u.trans (e j z).symm⟩⟩

theorem value_eq (p : Finitary P) (clear : ¬ Branch P) (h : Solves P D₀ F)
    (n : N M) (a : M.mem n.v D₀) : value P n = read M F n.v := by
  apply pick_spec (p:=HasRank P n) ⟨D₀,F,h,a,rfl⟩
  rintro x ⟨D₁,G,k,b,rfl⟩
  exact agree_rank p clear k h n b a

theorem done_eq (p : Finitary P) (clear : ¬ Branch P) {n : N M} (a : Done P n) :
    (∀ j, Edge P j n → Done P j) ∧
    ∀ x, M.mem x (value P n) ↔ ∃ j, Edge P j n ∧ x = value P j := by
  obtain ⟨D₀,F,h,u⟩ := a
  have d := (h n u).1
  refine ⟨fun j e => ⟨D₀,F,h,d j e⟩,fun x => ?_⟩
  rw [value_eq p clear h n u,(h n u).2]
  exact ⟨fun ⟨j,z,k⟩ => ⟨j,z,k.trans (value_eq p clear h j (d j z)).symm⟩,
    fun ⟨j,z,k⟩ => ⟨j,z,k.trans (value_eq p clear h j (d j z))⟩⟩

theorem sepN {Q : N M → Prop} (d : D (base M) (fun z => Q (asN M z))) :
    ∃ T, (∀ n : N M, M.mem n.v T ↔ Q n) ∧ M.sub T M.omega := by
  obtain ⟨T,h⟩ := sep M.omega d
  exact ⟨T,fun n => by rw [h,asN_v,and_iff_right n.ok],fun z u => ((h z).mp u).1⟩

theorem obj_graph {f : N M → M.obj} (d : V (base M) (fun z => f (asN M z))) :
    ∃ F, ∀ n, read M F n.v = f n := by
  obtain ⟨F,h⟩ := IU823FO.replace M.omega ((V.root _).ord d)
  refine ⟨F,fun n => ?_⟩
  apply pick_spec (p:=M.atPair F n.v) ((h _).mpr ⟨n.v,n.ok,by rw [asN_v]⟩)
  intro z hz
  obtain ⟨x,_,e⟩ := (h _).mp hz
  obtain ⟨rfl,u⟩ := op_inj (M:=M) e
  rwa [asN_v] at u

end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M}
variable {s : Fn M}

variable {P : N M → N M → Real M → Prop}

/-- A minimal unranked node would have ranked children. Replacement
collects their unique values and supplies the next membership rank. -/
theorem all_done (p : Finitary P) (clear : ¬ Branch P) (n : N M) : Done P n := by
  apply Classical.byContradiction; intro no
  obtain ⟨i,hi,stop⟩ := minimum_node p clear (Q:=fun i => ¬ Done P i)
    (fun u => (ddone p u).neg) ⟨n,no⟩
  have childDone (j) (e : Edge P j i) : Done P j := Classical.byContradiction (stop j e)
  have a := Num.norm (V.root M)
  obtain ⟨T,t,sub⟩ := sepN (Q:=fun j => Edge P j i) (dedge p a (Num.const i))
  obtain ⟨r,u⟩ := IU823FO.replace T (dvalue p a)
  have spec (x : M.obj) : M.mem x r ↔ ∃ j, Edge P j i ∧ x = value P j := by
    rw [u]
    constructor
    · rintro ⟨y,k,rfl⟩
      let j : N M := ⟨y,sub y k⟩
      exact ⟨j,(t j).mp k,congrArg (value P) (asN_v j)⟩
    · rintro ⟨j,e,rfl⟩
      exact ⟨j.v,(t _).mpr e,by rw [asN_v]⟩
  obtain ⟨U,hU,_⟩ := sepN (Q:=fun j => j = i ∨ Done P j)
    ((a.eq (Num.const i)).or (ddone p a))
  let f (j : N M) := if j = i then r else value P j
  have df : V (base M) (fun x => f (asN M x)) :=
    V.ite (a.eq (Num.const i)) (V.const r) (dvalue p a)
  obtain ⟨F,hF⟩ := obj_graph (f:=f) df
  have old (j) (d : Done P j) : read M F j.v = value P j := by
    have e : j ≠ i := fun k => hi (k ▸ d)
    rw [hF]; exact ite_eq_right e
  apply hi
  refine ⟨U,F,?_,(hU _).mpr (.inl rfl)⟩
  intro j hj
  have step : (∀ k, Edge P k j → Done P k) ∧
      ∀ x, M.mem x (read M F j.v) ↔ ∃ k, Edge P k j ∧ x = value P k := by
    rcases (hU _).mp hj with rfl|d
    · rw [hF]; unfold f; rw [ite_eq_left rfl]
      exact ⟨childDone,spec⟩
    · rw [old _ d]
      exact done_eq p clear d
  refine ⟨fun k e => (hU _).mpr (.inr (step.1 k e)),fun x => ?_⟩
  rw [step.2]
  exact ⟨fun ⟨k,e,h⟩ => ⟨k,e,h.trans (old k (step.1 k e)).symm⟩,
    fun ⟨k,e,h⟩ => ⟨k,e,h.trans (old k (step.1 k e))⟩⟩

theorem rank_exists (p : Finitary P) (clear : ¬ Branch P) : ∃ R, Ranked P R := by
  obtain ⟨R,h⟩ := obj_graph (f:=value P) (dvalue p (Num.norm (V.root M)))
  refine ⟨R,?_⟩
  intro n w v a b c
  rw [h,h]
  apply ((done_eq p clear (all_done p clear (cp n w))).2 _).mpr
  exact ⟨cp (S n) v,by simp only [Edge,lo_cp,hi_cp]; exact ⟨trivial,a,b,c⟩,rfl⟩

end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M}
variable {s : Fn M}

theorem ranking_test (r : Real M) :
    Sound r ↔ ∀ (rev : Bool) (K : N M), ∃ R, Ranked (Failure r rev K) R := by
  refine ⟨fun h rev K => ?_,sound_of_rankings _⟩
  exact rank_exists (finitary _ _ _) ((reduction_iff r).mp h rev K)

theorem real_graph (M : Model.{u}) {g : Real M → Real M} (d : MapCode g) :
    ∃ F, ∀ z, M.mem z F ↔ ∃ a, z = M.ordered a.v (g a).v := by
  have df : V (base M) (fun z => M.ordered z (g (view M z)).v) :=
    (V.root _).ord (d (RV.view (V.root _))).v
  obtain ⟨F,h⟩ := IU823FO.replace (M.power M.omega) df
  refine ⟨F,fun z => ?_⟩
  rw [h]
  constructor
  · rintro ⟨v,hv,rfl⟩
    let a : Real M := ⟨v,(M.power_spec _ _).mp hv⟩
    exact ⟨a,congrArg (fun x => M.ordered v (g x).v) (view_eq a)⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a.v,(M.power_spec _ _).mpr a.sub,by rw [view_eq]⟩

/-- A tree on finite binary words is a function with a graph in M.
Only the output bit at the specified index is read. -/
def tableMap (t : Fn M) (a : Real M) :=
  tape (fun i => look (t (initial a (S i))) i)

theorem table_local {t : Fn M} (dt : Inside t) : MapCode (tableMap t) := by
  intro Γ A x a
  have i := Num.norm (V.last A)
  apply FnV.tape
  exact ((FnV.fixed dt).call (dinit a.up i.s)).look i

theorem table_bit {t : Fn M} (dt : Inside t) (a : Real M) (i : N M) :
    bit (tableMap t a) i = bool (look (t (initial a (S i))) i) := by
  have u := Num.norm (V.root M)
  have h : Inside (fun j => look (t (initial a (S j))) j) :=
    graph_exists (((FnV.fixed dt).call (dinit (RV.const a) u.s)).look u)
  exact h.bit_tape _

theorem initial_eq {a b : Real M} {n : N M} (h : Agree a b n) :
    initial a n = initial b n := by
  apply D.ind (r:=fun i => Agree a b i → initial a i = initial b i) _ _ _ n h
  · apply D.imp
    · apply dagree <;> fr
    apply Num.eq <;> apply dinit <;> fr
  · intro _
    unfold initial tab stack
    rw [iter_zero _ (s:=fun j w => cp (bit a j) w)
      (fun e d => ((FnV.fixed (bitIn a)).call e).cp d),
      iter_zero _ (s:=fun j w => cp (bit b j) w)
      (fun e d => ((FnV.fixed (bitIn b)).call e).cp d)]
  intro i ih e
  have p := (cp_inj (ih (e.short (.inr (next _))))).2
  unfold initial tab
  rw [stack_s (bitIn a),stack_s (bitIn b),p,e i (next _)]

theorem table_cont {t : Fn M} (dt : Inside t) : Continuous (tableMap t) := by
  intro a n
  refine ⟨n,fun b e i hi => ?_⟩
  rw [table_bit dt,table_bit dt,initial_eq (e.short (Sle.mpr hi))]

def Tree (m t : Fn M) :=
  Inside m ∧ Inside t ∧ m 0 = 0 ∧ (∀ n, m n < m (S n)) ∧
    ∀ a n, lo (t (initial a n)) = m n ∧ Fits (tableMap t a) (t (initial a n))

theorem Tree.inc {m t : Fn M} (u : Tree m t) (n : N M) : n ≤ m n := by
  apply D.ind (r:=fun i => i ≤ m i) _ (zle _) _ n
  · have v := Num.norm (V.root M)
    exact v.le ((FnV.fixed u.1).call v)
  · intro i h; exact Sle.mpr (llt h (u.2.2.2.1 i))

theorem Tree.prefix {m t : Fn M} (u : Tree m t) : Prefix m (tableMap t) := by
  intro n a b h
  obtain ⟨l,p⟩ := u.2.2.2.2 a n
  have k := (u.2.2.2.2 b n).2
  rw [← initial_eq h] at k
  rw [← l]
  exact p.compare k

def ReadsPrefix (r a b : Real M) (n : N M) := ∀ i, i < n → OutputAt r a i (bit b i)

theorem coded_compact_test {r : Real M} (ds : Inside s) (c : Codes s r)
    {a p m t : Fn M} (hp : Tree a p) (ht : Tree m t) :
    ((∀ x, Domain s (tableMap p x)) ∧
      (∀ x, ∃ y, lift s (tableMap p y) = tableMap t x) ∧
      ∀ n x y, Accuracy m n x y (tableMap t x) (tableMap t y)) ↔
    ((∀ j, ∃ l, ∀ w, AtDepth r j l (tableMap p (padded w))) ∧
      (∀ w n, ∃ v, ReadsPrefix r (tableMap p (padded v)) (tableMap t (padded w)) n) ∧
      ∀ n v w, Accuracy m n (padded v) (padded w)
        (tableMap t (padded v)) (tableMap t (padded w))) := by
  have d : MapCode (tableMap p) := table_local hp.2.1
  have u := table_cont hp.2.1
  rw [compact_requirements ds c d u m ht.inc ht.prefix]
  have dom (h : ∀ j, ∃ l, ∀ w, AtDepth r j l (tableMap p (padded w))) (x) :
      Domain s (tableMap p x) := (c.domain _).mp ((meet_test d u r).mpr h x)
  constructor
  · rintro ⟨h,k,b⟩
    refine ⟨h,fun w n => ?_,b⟩
    obtain ⟨v,e⟩ := k w n
    exact ⟨v,fun i hi => (c.out ds (dom h _) i _).mpr (e i hi).symm⟩
  · rintro ⟨h,k,b⟩
    refine ⟨h,fun w n => ?_,b⟩
    obtain ⟨v,e⟩ := k w n
    exact ⟨v,fun i hi => ((c.out ds (dom h _) i _).mp (e i hi)).symm⟩

/-- An arbitrary internally full set, with real-coded Gδ domain, actual
graph and both families of rankings. No external fullness assumption. -/
theorem full_coded_lift (ad : AD M) {B : M.obj} (h : Full M B) :
    ∃ (J W : M.obj) (s : Fn M) (r : Real M) (D₀ F : M.obj),
      Bijection M B J ∧ Payoff M J W ∧ Wins M W False ∧ Strategy J s ∧ Codes s r ∧
      (∀ z, M.mem z D₀ ↔ ∃ a : Real M, z = a.v ∧ Gdelta r a) ∧
      (∀ z, M.mem z F ↔ ∃ a : Real M, Gdelta r a ∧ z = M.ordered a.v (lift s a).v) ∧
      (∀ j a, TestAt r j a → ∃ l, ∀ b, Agree a b l → TestAt r j b) ∧
      (∀ v, ∃ a, Fits a v ∧ Gdelta r a) ∧
      (∀ a, Gdelta r a → ∀ b, Decodes r a b ↔ lift s a = b) ∧
      (∀ a, Gdelta r a → ∀ n, ∃ l, ∀ b, Agree a b l → Agree (lift s a) (lift s b) n) ∧
      (∀ a, Gdelta r a → Rel J a (lift s a) ∧ M.mem (cls (lift s a)) B) ∧
      Sound r ∧ ∀ (rev : Bool) (K : N M), ∃ R, Ranked (Failure r rev K) R := by
  obtain ⟨J,hJ⟩ := h
  obtain ⟨W,s,r,D₀,F,hw,w,t,c,d,f,o,e,z,ct,hits,red⟩ := internal_lift ad hJ
  have sound : Sound r := by
    intro a b x y ha hx hb hy
    rw [← (z _ ha _).mp hx,← (z _ hb _).mp hy]
    exact red _ _ ha hb
  exact ⟨J,W,s,r,D₀,F,hJ,hw,w,t,c,d,f,o,e,z,ct,hits,sound,(ranking_test r).mp sound⟩

end IU823FO.CM642
end

import ReindexLabels1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Canonical
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {n P ord h j s a t k i l b w v u : A → S.{u}}
variable (H : Hosts V) (C : Coding V O K Rl)

/-- The later value in v is the right operand. -/
def ProductAt (h v i b x : S.{u}) :=
  ∃ u ∈ H.pool, pairSet i u ∈ v ∧ ∃ y ∈ H.pool, pairSet b y ∈ v ∧ H.mul h x y u

theorem productAtD (hh : T c R h) (hv : T c R v) (hi : T c R i) (hb : T c R b)
    (hx : T c R x) :
    D c R (fun r => ProductAt H (h r) (v r) (i r) (b r) (x r)) :=
  (con c H.poolIn).some ((hv.wk.edge hi.wk (var c)).and
    ((con c H.poolIn).some ((hv.wk.wk.edge hb.wk.wk (var c)).and
      (H.mulD hh.wk.wk hx.wk.wk (var c) (var c).wk))))

def TraceStep (P ord h j s a t k v i : S.{u}) :=
  ∃ b ∈ O, next O i b ∧ ∃ l ∈ P, pairSet i l ∈ ord ∧
    ∃ x ∈ H.pool, H.atSlot C h j s a t l k x ∧ ProductAt H h v i b x

theorem stepD (hp : T c R P) (hf : T c R ord) (hh : T c R h) (hj : T c R j)
    (hs : T c R s) (ha : T c R a) (ht : T c R t) (hk : T c R k)
    (hv : T c R v) (hi : T c R i) :
    D c R (fun r => TraceStep H C (P r) (ord r) (h r) (j r) (s r) (a r) (t r)
      (k r) (v r) (i r)) :=
  (con c C.omega).some ((nextD C.omega hi.wk (var c)).and
    (hp.wk.some ((hf.wk.wk.edge hi.wk.wk (var c)).and
      ((con c H.poolIn).some
        ((H.atSlotD C hh.wk.wk.wk hj.wk.wk.wk hs.wk.wk.wk ha.wk.wk.wk ht.wk.wk.wk
          (var c).wk hk.wk.wk.wk (var c)).and
          (productAtD H hh.wk.wk.wk hv.wk.wk.wk hi.wk.wk.wk (var c).wk.wk (var c)))))))

variable (N : Clock O)

def TraceBody (n P ord h j s a t k u v : S.{u}) :=
  n ∈ O ∧ OrderGraph n P ord ∧ (∃ b ∈ O, next O n b ∧ SetFunction b H.pool v) ∧
    pairSet (N.tick 0) u ∈ v ∧ (∃ e ∈ H.pool, pairSet n e ∈ v ∧ H.one h e) ∧
    ∀ i ∈ n, TraceStep H C P ord h j s a t k v i

def RawWordTrace (n P ord h j s a t k u : S.{u}) :=
  ∃ v ∈ V, TraceBody H C N n P ord h j s a t k u v

theorem traceBodyD (hn : T c R n) (hp : T c R P) (hf : T c R ord) (hh : T c R h)
    (hj : T c R j) (hs : T c R s) (ha : T c R a) (ht : T c R t) (hk : T c R k)
    (hu : T c R u) (hv : T c R v) :
    D c R (fun r => TraceBody H C N (n r) (P r) (ord r) (h r) (j r) (s r) (a r)
      (t r) (k r) (u r) (v r)) :=
  (hn.mem (con c C.omega)).and ((orderD hn hp hf).and
    (((con c C.omega).some ((nextD C.omega hn.wk (var c)).and
      (functionD (var c) (con c H.poolIn) hv.wk))).and
      ((hv.edge (con c (c.down C.omega (N.mem 0))) hu).and
        (((con c H.poolIn).some ((hv.wk.edge hn.wk (var c)).and (H.oneD hh.wk (var c)))).and
          (hn.all (stepD H C hp.wk hf.wk hh.wk hj.wk hs.wk ha.wk ht.wk hk.wk hv.wk (var c)))))))

theorem rawWordTraceD (hn : T c R n) (hp : T c R P) (hf : T c R ord) (hh : T c R h)
    (hj : T c R j) (hs : T c R s) (ha : T c R a) (ht : T c R t) (hk : T c R k)
    (hu : T c R u) :
    D c R (fun r => RawWordTrace H C N (n r) (P r) (ord r) (h r) (j r) (s r) (a r)
      (t r) (k r) (u r)) :=
  (traceBodyD H C N hn.wk hp.wk hf.wk hh.wk hj.wk hs.wk ha.wk ht.wk hk.wk hu.wk (var c)).existsV

end IU1795.Ordinary.Canonical
end

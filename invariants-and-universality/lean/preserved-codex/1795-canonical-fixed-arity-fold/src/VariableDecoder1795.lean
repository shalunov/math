import OrderReadback1795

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

variable (N : Clock O)

/-- The compatibility test uses the full original position set. -/
def AllSlots (P h j s a t : S.{u}) :=
  H.test O K h j s ∧ C.label j s a ∧
    ∀ l ∈ P, ∀ k ∈ O, ∃ x ∈ H.pool, H.atSlot C h j s a t l k x

def TraceRead (n P ord h t k : S.{u}) :=
  ∃ j ∈ K, ∃ s ∈ C.streams, ∃ a ∈ K, AllSlots H C P h j s a t ∧
    ∃ u ∈ H.pool, RawWordTrace H C N n P ord h j s a t k u ∧ H.accepts O K h j s u

/-- The public input here is a canonical argument on n. Quantify over
an actual transported argument in V, and use it in all slots and steps. -/
def RawBit (n P ord h arg k : S.{u}) :=
  SetFunction n K arg ∧ ∃ t ∈ V, SetFunction P K t ∧
    Reindexed n P K ord t arg ∧ TraceRead H C N n P ord h t k

theorem allSlotsD (hp : T c R P) (hh : T c R h) (hj : T c R j)
    (hs : T c R s) (ha : T c R a) (ht : T c R t) :
    D c R (fun r => AllSlots H C (P r) (h r) (j r) (s r) (a r) (t r)) :=
  (H.testD C hh hj hs).and ((C.labelD hj hs ha).and
    (hp.all ((con c C.omega).all ((con c H.poolIn).some
      (H.atSlotD C hh.wk.wk.wk hj.wk.wk.wk hs.wk.wk.wk ha.wk.wk.wk ht.wk.wk.wk
        (var c).wk.wk (var c).wk (var c))))))

theorem traceReadD (hn : T c R n) (hp : T c R P) (hf : T c R ord) (hh : T c R h)
    (ht : T c R t) (hk : T c R k) :
    D c R (fun r => TraceRead H C N (n r) (P r) (ord r) (h r) (t r) (k r)) :=
  (con c C.kappa).some ((con c C.streamsIn).some ((con c C.kappa).some
    ((allSlotsD H C hp.wk.wk.wk hh.wk.wk.wk (var c).wk.wk (var c).wk (var c)
      ht.wk.wk.wk).and ((con c H.poolIn).some
        ((rawWordTraceD H C N hn.wk.wk.wk.wk hp.wk.wk.wk.wk hf.wk.wk.wk.wk hh.wk.wk.wk.wk
          (var c).wk.wk.wk (var c).wk.wk (var c).wk ht.wk.wk.wk.wk hk.wk.wk.wk.wk (var c)).and
          (H.acceptsD C hh.wk.wk.wk.wk (var c).wk.wk.wk (var c).wk.wk (var c)))))))

theorem rawBitD (hn : T c R n) (hp : T c R P) (hf : T c R ord) (hh : T c R h)
    (ht : T c R t) (hk : T c R k) :
    D c R (fun r => RawBit H C N (n r) (P r) (ord r) (h r) (t r) (k r)) :=
  (functionD hn (con c C.kappa) ht).and
    (((functionD hp.wk (con c C.kappa) (var c)).and
      ((reindexedD hn.wk hp.wk (con c C.kappa) hf.wk (var c) ht.wk).and
        (traceReadD H C N hn.wk hp.wk hf.wk hh.wk (var c) hk.wk))).existsV)

def RawOutput (n P ord h arg y : S.{u}) :=
  ∀ k ∈ O, k ∈ y ↔ RawBit H C N n P ord h arg k

theorem rawOutputD (hn : T c R n) (hp : T c R P) (hf : T c R ord) (hh : T c R h)
    (ht : T c R t) (hy : T c R y) :
    D c R (fun r => RawOutput H C N (n r) (P r) (ord r) (h r) (t r) (y r)) :=
  (con c C.omega).all (((var c).mem hy.wk).bi
    (rawBitD H C N hn.wk hp.wk hf.wk hh.wk ht.wk (var c)))

end IU1795.Ordinary.Canonical
end

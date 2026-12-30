import FirstJump.Internal.Estimates.Scheme

/-! Real-valued majorants through their strict subgraphs. The fourth
independent lane can serve as the vertical coordinate. The exceptional
set is on (m,u), so nullity does not depend on the vertical coordinate. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal.Rounding
open FirstJump.Coding.Internal
variable {H : N M → Real M → N M → Fn M}
open FirstJump.Scalar.Internal
variable {X R : Real M} {ℓ L : N M} {q : Selector M}

def Subgraph (M : Model.{u}) := Real M → Real M → Real M → Real M → Prop
def Charted (E : Subgraph M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {V W X Y}, RV A V → RV A W → RV A X → RV A Y →
    D A (fun z => E (V z) (W z) (X z) (Y z))

def vertical (y : Real M) := lane (S (S 1)) y
def sliceEvent (X R : Real M) (L : N M) (q : Selector M) (E : Subgraph M)
    (z : Real M → Real M) (y : Real M) :=
  front R L (seed y) ∧ q.Hit (lane 0 y) (lane 1 y) ∧
    E (z y) (action X (lane 0 y)) (lane 1 y) (vertical y)

variable {B W : Subgraph M} {z : Real M → Real M}

def violation (B W : Subgraph M) (z m u : Real M) :=
  ∃ t, B z m u t ∧ ¬W z m u t

theorem violationD (h : Charted B) (g : Charted W) : TriRegion M (violation B W) := by
  intro Γ A I J K i j k
  unfold violation
  apply D.exR
  let t := RV.view (V.last A)
  exact (h i.up j.up k.up t).and (g i.up j.up k.up t).neg

theorem sliceD {Y Z : Γ → Real M} (e : Charted B)
    (X R : Real M) (L : N M) (q : Selector M) (y : RV A Y) (z : RV A Z) :
    D A (fun i => front R L (seed (Y i)) ∧ q.Hit (lane 0 (Y i)) (lane 1 (Y i)) ∧
      B (Z i) (action X (lane 0 (Y i))) (lane 1 (Y i)) (vertical (Y i))) :=
  (cylinder_region R L (seedD y)).and
    ((q.hitD (laneD (Num.const _) y) (laneD (Num.const _) y)).and
      (e z (transformD M (laneD (Num.const _) y) (RV.const X))
        (laneD (Num.const _) y) (laneD (Num.const _) y)))

theorem slice_ae {s : Fn M} (ad : AD M) (h : triple (1 : N M) ≤ ℓ)
    (u : Strip ℓ X) (a : Clock s) (j : Charted B) (w : Charted W)
    (e : ∀ v, PairNull (violation B W v)) (x : Real M) (d : N M) :
    NullSet (fun y => sliceEvent X R L q B (prefixVertex s x d) y ∧
      ¬sliceEvent X R L q W (prefixVertex s x d) y) := by
  obtain ⟨_,p,g,t⟩ := finite_range a d
  intro k
  apply (ae_selected (Z:=violation B W) (v:=prefixVertex s x d) ad
    (scalar_regular h u) (scalar_marginal h u) (violationD j w) e g
    (fun y => let ⟨i,_,r⟩ := t x (seed y); ⟨i,r⟩)
    (fun y => front R L (seed y)) q k).sub
  exact fun y f => ⟨f.1.1,f.1.2.1,vertical y,f.1.2.2,fun b => f.2 ⟨f.1.1,f.1.2.1,b⟩⟩

theorem lower {F : N M → Dyad M} {C : N M} {b : Dyad M} {x : Real M}
    (ad : AD M) (h : triple (1 : N M) ≤ ℓ) (u : Strip ℓ X) (a : Majorant H)
    (j : Charted B) (w : Charted W) (o : ∀ m y t, Overt (fun z => B z m y t))
    (e : ∀ v, PairNull (violation B W v))
    (price : ∀ i, Ceiling (sliceEvent X R L q W (prefixVertex (Coding.Internal.plan H) x i))
      (deflate (F i + Dyad.unit i) (plus L q.k)))
    (f : InternalSeq F) (s : Steps L C F) (cut : Under L C F b) :
    Ceiling (sliceEvent X R L q B (vertex (Coding.Internal.plan H) x)) (deflate b (plus L q.k)) := by
  have t := clock a.internal
  have p : Region M (sliceEvent X R L q B (vertex (Coding.Internal.plan H) x)) :=
    fun y => sliceD j X R L q y (vD (FnV.fixed t.inside) (RV.const x) (seedD y))
  have v : ChoiceDef M (fun i => sliceEvent X R L q B (prefixVertex (Coding.Internal.plan H) x i)) :=
    fun i y => sliceD j X R L q y (vdD (FnV.fixed t.inside) i (RV.const x) (seedD y))
  apply eventual_price ad p v _ (slice_ae ad h u t j w e x)
  · obtain ⟨c,z,d,g⟩ := (under_iff f s).mp cut
    obtain ⟨k,y⟩ := Dyad.gap z
    exact ⟨plus d k,fun i l => (price i).mono (deflate_mono (Dyad.le_of
      (Dyad.le_lt (Dyad.mono (g i (ll (leP _ _) l)) (Dyad.decrease 1 (ll (leQ _ _) l))) y)) _)⟩
  rintro y ⟨u,r,z⟩
  obtain ⟨m,l⟩ := o _ _ _ _ z
  exact ⟨m,fun i a => ⟨u,r,l _ (fun j t => (agree_limit _ _ _ a j t).symm)⟩⟩

end FirstJump.Internal.Estimates

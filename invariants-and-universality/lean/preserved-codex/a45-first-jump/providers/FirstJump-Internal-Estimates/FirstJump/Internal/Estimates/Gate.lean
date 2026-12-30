import FirstJump.Internal.Estimates.Decode
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 180000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Coding.Internal RR.Internal.Reading
variable {H : N M → Real M → N M → Fn M}
variable {T Z : Real M → Real M} {t : Frame M} {q : Selector M}
  {n d k : N M} {x : Real M} {a : Dyad M}
open FirstJump.Scalar.Internal FirstJump.Majorants.Internal
variable {G : Real M → Fn M} {β : Real M → Real M} {row lev : Fn M}
  {E X Y W : Real M} {ℓ : N M}
open RR.Internal RR.Internal.Cubical

variable {r m j : N M}
open FirstJump.Coding.Internal (plan)

open FirstJump.PackedInternal (read selected exponent selected_iff)
open FirstJump.Internal.Shifted (Selection tables chartRow chartRow_in lev_chartRow)
open FirstJump.SlackInternal (two)
variable {F : Real M → M.obj} {f C τ μ : Real M → Real M}
  {p a z : N M} {I : Γ → N M} {B : Real M}


def lossIndex (d p : N M) := plus two (plus (lo p) (lo (hi d)))

def gate (E : Real M) (β C : Real M → Real M) (d ℓ p n a : N M) (X : Real M) :=
  ∃ b, representsTable a b ∧
    cut E β C (plan (L2.grid (tables C) (chartRow d))) (chartRow d)
      ℓ (lossIndex d p) (S n) (asSelector a b) X

def keys (E : Real M) (β C : Real M → Real M) (d : N M) : RecoveryInternal.Cuts M :=
  fun i _ X => hi (hi i) = cp 1 two ∧
    gate E β C d (lo (lo i)) (hi (lo i)) (lo (lo (hi i))) (hi (lo (hi i))) X

theorem key_spec (E : Real M) (β C : Real M → Real M)
    (d ℓ p n a j k : N M) (x X : Real M) :
    keys E β C d (cp (EstimateReceiver.tag ℓ p) (cp (cp n a) (cp j k))) x X ↔
      cp j k = cp 1 two ∧ gate E β C d ℓ p n a X := by
  simp only [keys,EstimateReceiver.tag,lo_cp,hi_cp]

def codedKeys (E : Real M) (β C : Real M → Real M) (s row : Fn M) (d : N M) :
    RecoveryInternal.Cuts M :=
  fun i _ X => hi (hi i) = cp 1 two ∧
    ∃ b, representsTable (hi (lo (hi i))) b ∧
    cut E β C s row (lo (lo i)) (lossIndex d (hi (lo i))) (S (lo (lo (hi i))))
       (asSelector (hi (lo (hi i))) b) X

theorem coded_def (E : Real M) (d : N M) (b : InModel β) (c : InModel C)
    {s : Fn M} (g : Inside s) (e : Inside row) :
    RecoveryInternal.Defined (codedKeys E β C s row d) := by
  intro Γ A I X Y i _ y
  let t := Num.norm (V.last A)
  let q := i.hi.lo.hi.up
  have z := cutD E b c g e i.lo.lo.up
    ((Num.const two).add (i.lo.hi.lo.up.add (Num.const (lo (hi d))))) i.hi.lo.lo.s.up
    (Q:=fun z : Γ × M.obj => asSelector (hi (lo (hi (I z.1)))) (asN M z.2))
    ⟨q.lo,q.hi.lo,t⟩ y.up
  apply D.and (i.hi.hi.eq (Num.const (cp 1 two)))
  apply D.exN
  exact (representsD q t).and z

theorem key_def (h : Selection F E d f β C τ μ) :
    RecoveryInternal.Defined (keys E β C d) :=
  coded_def E d (fun x => h.params.bases.graph x) (fun x => h.params.charts.graph x)
    (clock h.grid.internal).inside (chartRow_in d)

theorem key_open (E : Real M) (β C : Real M → Real M) (d : N M) :
    RecoveryInternal.OpenCuts (keys E β C d) := by
  rintro i x w ⟨a,b,t,v⟩
  obtain ⟨n,g⟩ := cut_open w v
  exact ⟨n,fun _ _ _ e => ⟨a,b,t,g _ e⟩⟩

theorem key_outside (E : Real M) (β C : Real M → Real M) (d : N M) :
    EstimateReceiver.Exterior (keys E β C d) := by
  intro ℓ _ X k x y w n q
  obtain ⟨b,t⟩ := has_table q
  exact (key_spec _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨rfl,b,t,cut_outside w⟩

theorem key_separation (ad : AD M) (h : Selection F E d f β C τ μ) :
    EstimateReceiver.Separation (keys E β C d) := by
  have b : InModel β := fun x => h.params.bases.graph x
  have bc : PrefixContinuous β := by
    intro x i
    obtain ⟨m,w⟩ := h.params.continuous x i
    exact ⟨m,fun y e => (w y e).1⟩
  intro ℓ u X k x y z v w t
  obtain ⟨l,g⟩ := separated_claim ad u b bc h.internal h.continuous (chartRow_in d)
    (lev_chartRow d) h.family v w t (lossIndex d (Cyl X k))
  have c : (fun x => Chart.record (tables C x)) = C := funext h.chart
  rw [c] at g
  refine ⟨l,fun q p => ?_⟩
  obtain ⟨a,r⟩ := has_table q
  exact (key_spec _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨rfl,a,r,
    g (S l) (.inr (next _)) _ (live_match r p)⟩

end FirstJump.Internal.Estimates

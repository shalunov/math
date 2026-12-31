import MartinLR.FixedWeights
import MartinLR.CaptureBridge

/-! Minimize the universal survivor class over *all* admissible
presentations. No program index is required to select this mark. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal AboveJump cone_cofinal)
open FirstJump.Minima.Internal (LexLE RandomMinimum EffectivelyClosed uniform_of_le vanLambalgen)
noncomputable section
namespace MartinLR
open Classical Computes Hyp
universe u
variable {M : Model.{u}} {x a m o K B : Real M} {P : Real M → Prop} {F : Real M → M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {y z t r A : Real M} {Γ : Type u} {C : Ctx M Γ} {X Y : Γ → Real M}
open FirstJump.Minima.Internal (evenPart oddPart even_join odd_join)
open FirstJump.Internal.Shifted (AE Regular Names present ShiftEq AdjoinsAE NearFull)
open RR.Internal.Chart RR.Internal.Consumer
variable {b s v : Real M} {i j n w : N M}

def Survivor (r : Real M) := Recovery.Outside (evenPart r) (oddPart r)

theorem survivor_closed (b : Real M) : EffectivelyClosed b Survivor :=
  (Recovery.Reader.self b).even.avoid (Recovery.Reader.self b).odd

theorem survivor_fiber (x r : Real M) :
    Recovery.Fiber Survivor x r ↔ Recovery.Outside x r := by
  rw [Recovery.Fiber,Survivor,even_join,odd_join]

def Pooled (o : Recovery.AddressOrder M) (b B m : Real M) :=
  Recovery.Least o.Lex (Recovery.Envelope b B Survivor) m

theorem pool_exists (o : Recovery.AddressOrder M) (b : Real M) (p : Coordinates B) :
    ∃ m, Pooled o b B m := by
  have h (v : Real M) : ∃ m, Recovery.Fiber Survivor v m := by
    obtain ⟨m,a⟩ := Recovery.outside_ne v
    exact ⟨m,(survivor_fiber v _).mpr a⟩
  exact o.compact_minimum (Recovery.closed_envelope (join_l b B)
    (scans_of_le (join_r b B)) (survivor_closed b)) (Recovery.envelope_ne p h)

theorem pool_mark {o : Recovery.AddressOrder M} (p : Coordinates B) (u : Pooled o b B m) :
    AE (fun s => Regular B s ∧ Recovery.MarkAt o.Lex (present b B s) m) ∧
    ∃ c, Names B c ∧ RR.Internal.Positive (Recovery.Attains b B c m Survivor) :=
  Recovery.common_mark p (survivor_closed b) u
    (fun v _ h => ((survivor_fiber v m).mp h.1).random)

theorem pool_degree (k : Full K) (l : TLe K b) (p : Coordinates B)
    (u : Pooled (suffixOrder k) b B m) :
    AE (fun s => Regular B s ∧
      degree (join (present b B s) m) = degree (hierarchy K (present b B s))) := by
  apply (pool_mark p u).1.mono
  rintro s ⟨r,a⟩
  exact ⟨r,(Wang.mark_hierarchy k (l.trans (join_l _ _))
    ((address_mark (bits_full k)).mp a)).1⟩

end MartinLR

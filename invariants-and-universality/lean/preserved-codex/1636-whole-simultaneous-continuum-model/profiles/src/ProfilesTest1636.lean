import RecordsUniversal1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Profiles
open IU16410 (Sets GroupCode Point DG)
open scoped Classical commutatorElement
open Cyclic Cosets Exponents Stitch
open Records (Operator Internal)
open Labelled (Tags Decoder tags_low)
variable {G H D' Z' : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {x' y' z' : Point G} {a' b' : Point H} {i' j' : V.N}
variable {s' : Cosets.Layer G} {t' : Cosets.Layer H}
variable {c' : Character s'.K D'} {d' : Character t'.K D'}
variable {δ : V.obj → V.obj → V.obj}

def zone (s : Cosets.Layer G) (x : Point G) := if s.K x then V.empty else V.one

theorem zoneD (s : Cosets.Layer G) {x : 𝒳 → Point G} (a : DG 𝒞 x) :
    DF 𝒞 (fun z => zone s (x z)) := by
  unfold zone
  apply branch
  · exact s.central.sub.1 a.up
  · exact DF.const _ _
  exact DF.const _ _

theorem test (s : Cosets.Layer G) (x : Point G) : zone s x = V.empty ↔ s.K x := by
  unfold zone
  split
  · rename_i h;exact ⟨fun _ => h,fun _ => rfl⟩
  rename_i h;exact ⟨fun e => ((two_tags V).2.2 e.symm).elim,fun a => (h a).elim⟩

def slot (s : Cosets.Layer G) (c : Character s.K D') (x : Point G) :=
  V.ordered (zone s x) (c.val x).v

theorem slotDF {x : 𝒳 → Point G} (a : DG 𝒞 x) (s : Cosets.Layer G) (c : Character s.K D') :
    DF 𝒞 (fun z => slot s c (x z)) := (zoneD s a).ordered (c.df a).val

theorem slot_mem (s : Cosets.Layer G) (c : Character s.K D') (x) :
    V.mem (slot s c x) (cross V V.two D'.carrier) := by
  apply pair_mem _ (c.val x).mem
  unfold zone
  split
  · exact (two_tags V).1
  exact (two_tags V).2.1

def sequence (s : Cosets.Layer G) (c : Character s.K D') (x : Point G) (i) :=
  slot s c (power x (N.read V i))
def unary (s : Cosets.Layer G) (c : Character s.K D') (x : Point G) :=
  vec V V.omega (sequence s c x)
theorem sequenceD (s : Cosets.Layer G) (c : Character s.K D') (x) :
    InternalFn V (sequence s c x) :=
  fun d => slotDF (internal_power (DG.const _ _) (DN.read d)) _ _

theorem unaryD (s : Cosets.Layer G) (c : Character s.K D') {x : 𝒳 → Point G} (a : DG 𝒞 x) :
    DF 𝒞 (fun z => unary s c (x z)) :=
  vectorsDF (φ:=fun z => sequence s c (x z)) (fun _ => sequenceD _ _ _)
    (slotDF (internal_power a.up.up (DN.read (DF.here _))) _ _)

theorem unary_at (s : Cosets.Layer G) (c : Character s.K D') (x) (i : V.N) :
    V.ev (unary s c x) i.val = slot s c (power x i) := by
  rw [unary,Records.valueAt (sequenceD s c x) i.nat,sequence,N.read_val]

theorem power_eq (e : unary s' c' x' = unary t' d' a') (i : V.N) :
    (s'.K (power x' i) ↔ t'.K (power a' i)) ∧ c'.val (power x' i) = d'.val (power a' i) := by
  have h := congrArg (fun z => V.ev z i.val) e
  rw [unary_at,unary_at] at h
  obtain ⟨a,b⟩ := ordered_inj (M:=V) h
  rw [←test,←test,a]
  exact ⟨Iff.rfl,Point.ext b⟩
end Profiles
end Interval
end IU1636.Relative

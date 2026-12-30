import FirstJump.Internal.Estimates.Index
import FirstJump.Internal.Estimates.Separation

/-! Convert an actual Coding grid to a certified selector table. The
normalizations for the random history, the fresh block and the fixed
outer cylinder are kept separate. -/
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
variable {T : Real M → Real M} {q : Selector M}
    {d n L m w : N M} {f : Fn M}

structure Frame (M : Model.{u}) where
  R : N M
  B : N M
  U : N M
  J : N M
  cr : Coins R
  cm : Coins B
  cu : Coins U
  ct : Coins J
  D : Real M → Prop
  v : Real M → N M
  addr : N M → N M → N M

namespace Frame
variable {t : Frame M}

def level (t : Frame M) := plus t.cm.width t.cu.width
structure Legal (t : Frame M) (T : Real M → Real M) (q : Selector M) : Prop where
  decode : Decoder t.cr t.cm T t.D t.v
  code : Address t.B t.U (pow t.level) t.addr
  width : q.l ≤ t.cr.width

def scaled (t : Frame M) (L : N M) (f : Fn M) (i j : N M) :=
  stretch (stretch (f (t.addr i j)) t.ct.width) L

def toTable (t : Frame M) (L w : N M) (f : Fn M) : Table M :=
  ⟨t.R,t.B,t.U,t.cr,t.cm,t.cu,t.D,t.v,plus t.level (plus w t.ct.width),t.scaled L f⟩

def Cost (k d m w : N M) (f : Fn M) :=
  stretch (accum f (pow k)) d ≤ stretch (stretch m (ev k)) w

theorem Legal.table (h : t.Legal T q) (v : Inside f) (e : Cost t.level d m w f) (L : N M) :
    (t.toTable L w f).Certified T q d (stretch m L) := by
  have a : Matrix (fun i j => f (t.addr i j)) := fun i j => (FnV.fixed v).call (h.code.defn i j)
  have b : Matrix (fun i j => stretch (f (t.addr i j)) t.ct.width) :=
    fun i j => stretchD (a i j) (Num.const _)
  refine ⟨h.decode,h.width,fun i j => stretchD (b i j) (Num.const _),?_⟩
  change stretch (norm₁ t.B t.U (t.scaled L f)) d ≤
    stretch (stretch m L) (denom t.cm t.cu (plus t.level (plus w t.ct.width)))
  have r : denom t.cm t.cu (plus t.level (plus w t.ct.width)) =
      plus (plus (ev t.level) w) t.ct.width := by
    unfold denom ev level
    simp only [add_assoc]
  unfold scaled
  rw [norm₁_scale b,norm₁_scale a,stretch_swap _ L d,stretch_swap _ t.ct.width d,
    r,←stretch_swap _ _ L,stretch_assoc,stretch_assoc _ (ev t.level) w]
  exact stretch_mono L (stretch_mono _ (ll (stretch_mono _ (h.code.bound_sum v)) e))

end Frame

theorem change_cost (h : Majorant H) (d n : N M) :
    Later fun k => Frame.Cost k d 1 (width (Coding.Internal.plan H) d) (envelope H d n k) := by
  apply (envelope_bound h d n).map
  intro k l
  unfold Frame.Cost ev
  rw [stretch_assoc]
  exact l

theorem initial_cost (h : Majorant H) (d n : N M) :
    Later fun k => Frame.Cost k n (states H d) 0 (startRow H d n k) := by
  apply (start_bound h d n).map
  intro k l
  unfold Frame.Cost ev
  rw [stretch_zero]
  have y : Coding.Internal.mass k = pow (plus k k) := (stretch_assoc _ _ _).symm
  rw [y,RR.Internal.Rounding.times_pow] at l
  exact l

end FirstJump.Internal.Estimates

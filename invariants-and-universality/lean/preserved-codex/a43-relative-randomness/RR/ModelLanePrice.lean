import RR.ModelFocused
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

variable {U : Real M → Prop} {b l : N M}

def positions (s k z : N M) := ∃ i, i < k ∧ z = cp s i
def duplicate (x : Real M) := tape (fun i => bit x (hi i))

theorem positionsD (s k : N M) : LocalPred M (positions s k) := by
  intro Γ A I i
  apply D.exN
  let t := Num.norm (V.last A)
  exact (t.lt (Num.const _)).and (i.up.eq ((Num.const _).cp t))

theorem duplicate_bit (x : Real M) (s i : N M) : bit (duplicate x) (cp s i) = bit x i := by
  have h : Inside (fun i => bit x (hi i)) :=
    graph_exists (bitD (RV.const _) (Num.norm (V.root M)).hi)
  rw [duplicate,h.bit_tape,bit_bool,hi_cp]

def window (s k w : N M) (x : Real M) := Cyl (lane s x) k = w
theorem windowD (s k : N M) : ChoiceDef M (window s k) :=
  fun i x => (cylD (laneD (Num.const _) x) (Num.const _)).eq i

theorem lane_agree (s : N M) (h : cp s k ≤ l) (v : Agree x y l) :
    Agree (lane s x) (lane s y) k := by
  intro i u
  rw [lane_bit,lane_bit]
  exact v _ (tll (cp_lt (strictR _ u)) h)

theorem lane_local (s : N M) (h : cp s k ≤ l) (p : Local k U) :
    Local l (fun x => U (lane s x)) := fun _ _ v => p _ _ (lane_agree s h v)

theorem windowL (s w : N M) (h : cp s k ≤ l) : Local l (window s k w) :=
  fun _ _ v t => (cyl_eq (lane_agree s h v)).symm.trans t

theorem window_cell (s k : N M) (x : Real M) :
    window s k (Cyl x k) = Cell (positions s k) (duplicate x) := by
  funext y
  apply propext
  constructor
  · intro h
    have q : Agree x (lane s y) k := agreeCyl (by rw [← h]; exact own _ _)
    rintro _ ⟨i,t,rfl⟩
    rw [duplicate_bit,←lane_bit]
    exact q i t
  intro v
  apply cyl_eq
  intro i t
  have h := v _ ⟨i,t,rfl⟩
  rwa [duplicate_bit,←lane_bit,eq_comm] at h

def factor (s k l : N M) := size (Cell (positions s k) (blank M)) l

theorem lane_count (s : N M) (h : cp s k ≤ l) (d : Region M U) (v : Local k U) :
    size (fun x => U (lane s x)) l = times (size U k) (factor s k l) := by
  have e : (fun x => U (lane s x)) = meeting (slice U k) (window s k) := by
    funext x
    apply propext
    exact ⟨fun t => ⟨_,⟨_,rfl,t⟩,rfl⟩,fun ⟨w,t,u⟩ => from_slice v (by rw [u]; exact t)⟩
  rw [e]
  apply meet_card (windowD s k) (size_card d k) (fun w _ => windowL s w h)
  · exact fun _ _ _ _ _ p q => p.symm.trans q
  rintro _ ⟨x,rfl,_⟩
  rw [window_cell]
  exact cell_eq (positionsD s k) _ _ l

theorem whole (k : N M) : size (Reading.universeSet (M:=M)) k = pow k := by
  have e : slice Reading.universeSet k = Level k := by
    funext w; apply propext
    exact ⟨fun ⟨x,t,_⟩ => ⟨x,t⟩,fun ⟨x,t⟩ => ⟨x,t,trivial⟩⟩
  rw [size,e,(level_count k).value]

theorem lane_total (s : N M) (h : cp s k ≤ l) :
    pow l = times (pow k) (factor s k l) := by
  have a := lane_count s h (Reading.univR M) (Reading.univL k)
  change size Reading.universeSet l = _ at a
  rwa [whole,whole] at a

theorem times_shift (m k n : N M) : times (stretch m k) n = stretch (times m n) k := by
  apply D.ind (r:=fun i => times (stretch m i) n = stretch (times m n) i) _ _ _ k
  · let z := Num.norm (V.root M)
    exact (timesD (stretchD (Num.const _) z) (Num.const _)).eq (stretchD (Num.const _) z)
  · rw [stretch_zero,stretch_zero]
  intro j t
  rw [stretch_s,add_times,t,stretch_s]

theorem lane_stage (s : N M) (d : Region M U) (v : Local k U) (p : Thin U b) :
    Thin (fun x => U (lane s x)) b := by
  have e := refl (cp s k)
  apply Reading.clopen_thin (P:=fun x => U (lane s x))
    (fun x => d (laneD (Num.const _) x)) (lane_local s e v)
  rw [lane_count s e d v,←times_shift,lane_total s e]
  exact Grid.scaled_mono (clopen_price d v p) _

theorem lane_price (s : N M) (p : Thin U b) : Thin (fun x => U (lane s x)) b := by
  obtain ⟨E,g,z⟩ := p
  let R := fun i x => stage E b i (lane s x)
  have t : ChoiceDef M R := fun i x => stageD (RV.const _) (Num.const _) i (laneD (Num.const _) x)
  have c : nested R := fun l _ => stage_mono l _
  have o (i) : Overt (R i) := (lane_local s (refl _) (stageL E b i)).overt
  have a (i) : Thin (R i) b := lane_stage s (stageR E b i) (stageL E b i)
    ⟨E,g,fun x => stage_open x⟩
  exact (union_price t c o a).sub fun x h => (covered E _ b).mp (z _ h)

end Shift
end Lottery
end Listing
end RR.Internal

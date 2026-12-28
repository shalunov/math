import IU1712GroundTables
/-! Three membership formulas for names of actual winning rosters,
guest-to-host maps with their ports, and missed guests. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion
variable {M N : ZFSet.{u}}

def Win (N : ZFSet.{u}) (k : Kind) (L t w : ZFSet.{u}) :=
  split N w fun I F => EqualSize N I t ∧ Relative.Covers N k L I F

def Miss (N : ZFSet.{u}) (k : Kind) (L w x : ZFSet.{u}) :=
  split N w fun I F => split N x fun X D => Guest N k L X D ∧ ¬ Answered N k I F X D

def MapData (N : ZFSet.{u}) (k : Kind) (I F X D y : ZFSet.{u}) :=
  split N y fun i h => i ∈ I ∧ split N h fun Y b => split N b fun H E =>
    Relative.At N F i Y H ∧ Relative.Embedding N k X D Y H E

def Response (N : ZFSet.{u}) (k : Kind) (q y : ZFSet.{u}) :=
  split N q fun w x => split N w fun I F => split N x fun X D => MapData N k I F X D y

section
variable {A : Type (u+1)} {c : Env N A}
  {l t w i f x d y q : A → ZFSet.{u}} (W : Space N) (k : Kind)
include W k

def winTest (hl : Slot c l) (ht : Slot c t) (hw : Slot c w) :
    Test c (fun z => Win N k (l z) (t z) (w z)) :=
  splitTest W hw (fun z I F => EqualSize N I (t z) ∧ Relative.Covers N k (l z) I F)
    ((Test.EqualSize W Slot.new.up ht.up.up).and (Test.Covers W k hl.up.up Slot.new.up Slot.new))

def missTest (hl : Slot c l) (hw : Slot c w) (hx : Slot c x) :
    Test c (fun z => Miss N k (l z) (w z) (x z)) :=
  splitTest W hw (fun z I F => split N (x z) fun X D =>
    Guest N k (l z) X D ∧ ¬ Answered N k I F X D)
    (splitTest W hx.up.up (fun z X D => Guest N k (l z.2.2) X D ∧ ¬ Answered N k z.2.1 z.1 X D)
      ((Test.Guest W k hl.up.up.up.up Slot.new.up Slot.new).and
        (Test.Answered W k Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new).not))

def mapTest (hi : Slot c i) (hf : Slot c f) (hx : Slot c x) (hd : Slot c d) (hy : Slot c y) :
    Test c (fun z => MapData N k (i z) (f z) (x z) (d z) (y z)) :=
  splitTest W hy (fun z j h => j ∈ i z ∧ split N h fun Y b => split N b fun H E =>
      Relative.At N (f z) j Y H ∧ Relative.Embedding N k (x z) (d z) Y H E)
    ((Test.mem Slot.new.up hi.up.up).and
      (splitTest W (ctx := c.more.more) Slot.new (fun z Y b => split N b fun H E =>
        Relative.At N (f z.2.2) z.2.1 Y H ∧ Relative.Embedding N k (x z.2.2) (d z.2.2) Y H E)
        (splitTest W (ctx := c.more.more.more.more) Slot.new (fun z H E =>
          Relative.At N (f z.2.2.2.2) z.2.2.2.1 z.2.1 H ∧
            Relative.Embedding N k (x z.2.2.2.2) (d z.2.2.2.2) z.2.1 H E)
          ((Test.At W hf.up.up.up.up.up.up Slot.new.up.up.up.up.up Slot.new.up.up.up Slot.new.up).and
            (Test.Embedding W k hx.up.up.up.up.up.up hd.up.up.up.up.up.up
              Slot.new.up.up.up Slot.new.up Slot.new)))))

def responseTest (hq : Slot c q) (hy : Slot c y) :
    Test c (fun z => Response N k (q z) (y z)) :=
  splitTest W hq (fun z a b => split N a fun I F =>
    split N b fun X D => MapData N k I F X D (y z))
    (splitTest W (ctx := c.more.more) Slot.new.up (fun z I F =>
      split N z.1 fun X D => MapData N k I F X D (y z.2.2))
      (splitTest W (ctx := c.more.more.more.more) Slot.new.up.up (fun z X D => MapData N k z.2.1 z.1 X D (y z.2.2.2.2))
        (mapTest W k Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new hy.up.up.up.up.up.up)))
end

variable (U : Space M) (W : Space N) (k : Kind)
def winCode := (winTest U k (arg M 2) (arg M 3) (arg M 0)).code
def missCode := (missTest U k (arg M 2) (arg M 1) (arg M 0)).code
def responseCode := (responseTest U k (arg M 1) (arg M 0)).code

theorem win_code : winCode U k = winCode W k := by cases k <;> rfl
theorem miss_code : missCode U k = missCode W k := by cases k <;> rfl
theorem response_code : responseCode U k = responseCode W k := by cases k <;> rfl

variable {v : Nat → ZFSet.{u}}
include W
theorem win_spec (h : Params N v) : Holds N v (winCode U k) ↔ Win N k (v 2) (v 3) (v 0) := by
  rw [win_code U W]
  exact (winTest W k (arg N 2) (arg N 3) (arg N 0)).sound v h

theorem miss_spec (h : Params N v) : Holds N v (missCode U k) ↔ Miss N k (v 2) (v 1) (v 0) := by
  rw [miss_code U W]
  exact (missTest W k (arg N 2) (arg N 1) (arg N 0)).sound v h

theorem response_spec (h : Params N v) :
    Holds N v (responseCode U k) ↔ Response N k (v 1) (v 0) := by
  rw [response_code U W]
  exact (responseTest W k (arg N 1) (arg N 0)).sound v h

end IU1712.Pairing
end

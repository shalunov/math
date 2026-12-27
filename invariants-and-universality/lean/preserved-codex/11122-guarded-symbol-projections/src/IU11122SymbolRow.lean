import IU11122BinaryRays

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S Q J B π ρ α β δ d E H Y G M dflt K F : V.obj}
variable {x y z n q r t u v w f g a L U : V.obj}

/-- All and only signed-rational codes in the symbol lane at n whose
address is present in the decoded subset of omega. -/
def SymbolRow (V : ZFCModel.{0}) (Q π ρ H n x u : V.obj) :=
  ∀ q, V.mem q u ↔ V.mem q Q ∧ V.mem (addr V π ρ V.one n q) (V.app H x)

/-- A formula with actual graph entries for all three applications. -/
def RowFormula (V : ZFCModel.{0}) (Q π ρ H tag n x u : V.obj) :=
  ∃ w, V.atPair H x w ∧ ∀ q, V.mem q u ↔
    V.mem q Q ∧ ∃ t, Address V π ρ tag n q t ∧ V.mem t w

theorem dRowFormula (V : ZFCModel.{0}) (Q π ρ H tag n x u : Nat) :
    V.D (fun s => RowFormula V (s Q) (s π) (s ρ) (s H) (s tag) (s n) (s x) (s u)) := by
  unfold RowFormula Address Slot
  int16410

theorem symbol_address_value (sl : Slots V J Q B π ρ)
    (ad : Address V π ρ V.one n q t) : addr V π ρ V.one n q = t := by
  obtain ⟨i,⟨_,rfl,a⟩,_,rfl,b⟩ := ad
  unfold addr
  rw [map_at sl.2.2.2.2.2.1 a,map_at sl.2.2.2.1 b]

theorem row_formula_iff (sl : Slots V J Q B π ρ) (ch : RealChart V d S α β E H)
    (mn : V.mem n V.omega) (mx : V.mem x S) :
    RowFormula V Q π ρ H V.one n x u ↔ SymbolRow V Q π ρ H n x u := by
  have mh := ch.2.1.1
  have test (q) (mq : V.mem q Q) :
      (∃ t, Address V π ρ V.one n q t ∧ V.mem t (V.app H x)) ↔
        V.mem (addr V π ρ V.one n q) (V.app H x) := by
    constructor
    · rintro ⟨t,ad,mt⟩
      rw [symbol_address_value sl ad]
      exact mt
    exact fun m => ⟨_,letter_addr sl mn ((sl.2.1 q).mp mq),m⟩
  constructor
  · rintro ⟨w,xw,read⟩
    obtain rfl := map_at mh xw
    exact fun q => (read q).trans (and_congr_right (test q))
  exact fun row => ⟨_,(mh.2 _ mx).2,fun q => (row q).trans (and_congr_right (test q)).symm⟩

theorem symbol_row_unique (a : SymbolRow V Q π ρ H n x u)
    (b : SymbolRow V Q π ρ H n x v) : u = v :=
  V.laws.ext _ _ fun q => (a q).trans (b q).symm

/-- Separation on the actual pool, on every input of the total decoder. -/
theorem symbol_row_exists (sl : Slots V J Q B π ρ) (ch : RealChart V d S α β E H)
    (mn : V.mem n V.omega) (mx : V.mem x S) :
    ∃! u, SymbolRow V Q π ρ H n x u := by
  obtain ⟨u,hu⟩ := V.cut Q (push π (push ρ (push V.one (push n (V.env (V.app H x))))))
    (fun s => ∃ t, Address V (s 1) (s 2) (s 3) (s 4) (s 0) t ∧ V.mem t (s 5))
    (by unfold Address Slot; int16410)
  have row := (row_formula_iff (u := u) sl ch mn mx).mp ⟨_,(ch.2.1.1.2 _ mx).2,hu⟩
  exact ⟨u,row,fun _ r => symbol_row_unique r row⟩

/-- Exact readback including all raw representatives. The typed pair
condition is used here only for identifying the row with the old M. -/
theorem symbol_row_readback (sl : Slots V J Q B π ρ)
    (hs : ∀ z, V.mem z S ↔ SignedCut V z) (rd : PairReader V S π ρ Y G M)
    (mn : V.mem n V.omega) (typed : V.mem (V.app H x) Y)
    (row : SymbolRow V Q π ρ H n x u) :
    u = V.app (V.app M (V.app H x)) n := by
  have data := rd.2.2.2 _ typed
  have ml := data.2.1
  apply V.laws.ext
  intro q
  rw [row q]
  constructor
  · rintro ⟨mq,bit⟩
    exact (unpack_symbol sl data.2.2 ml (letter_addr sl mn ((sl.2.1 q).mp mq))).mp bit
  intro mem
  have sq := (((hs _).mp (ml.2 _ mn).1).2.2.1 _ mem).1
  exact ⟨(sl.2.1 q).mpr sq,(unpack_symbol sl data.2.2 ml (letter_addr sl mn sq)).mpr mem⟩

end
end IU11122

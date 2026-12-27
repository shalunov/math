import IU11122TaggedRecord

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

def ChartInput (V : ZFCModel.{0}) (S π ρ w e l : V.obj) :=
  V.Map e V.omega V.omega ∧ V.Map l V.omega S ∧ Paired V π ρ e l w

theorem maps_same (me : V.Map e X Y) (mf : V.Map f X Z)
    (eq : ∀ i, V.mem i X → V.app e i = V.app f i) : e = f := by
  apply V.laws.ext
  intro t
  constructor
  · intro m
    obtain ⟨i,mi,rfl⟩ := me.1 _ m
    rw [eq i mi]
    exact (mf.2 _ mi).2
  intro m
  obtain ⟨i,mi,rfl⟩ := mf.1 _ m
  rw [← eq i mi]
  exact (me.2 _ mi).2

theorem paired_unique (sl : Slots V J Q B π ρ)
    (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (h : ChartInput V S π ρ w e l) (h' : ChartInput V S π ρ w f k) :
    e = f ∧ l = k := by
  obtain ⟨me,ml,pa⟩ := h
  obtain ⟨mf,mk,pb⟩ := h'
  constructor
  · apply maps_same me mf
    intro i mi
    have ad := digit_addr sl mi (mf.2 _ mi).1
    exact map_at me ((unpack_digit sl pa ad).mp ((unpack_digit sl pb ad).mpr (mf.2 _ mi).2))
  apply maps_same ml mk
  intro i mi
  apply V.laws.ext
  intro q
  by_cases sq : SignedQ V q
  · have ad := letter_addr sl mi sq
    exact (unpack_symbol sl pa ml ad).symm.trans (unpack_symbol sl pb mk ad)
  exact iff_of_false
    (fun m => sq ((((hs _).mp (ml.2 _ mi).1).2.2.1 _ m).1))
    (fun m => sq ((((hs _).mp (mk.2 _ mi).1).2.2.1 _ m).1))

theorem pair_total (sl : Slots V J Q B π ρ) (e l : V.obj) :
    ∃ w, V.sub w V.omega ∧ Paired V π ρ e l w := by
  obtain ⟨w,hw⟩ := V.cut V.omega
    (push π (push ρ (push V.empty (push V.one (push e (V.env l))))))
    (fun t => PairBit V (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 0)) (dPairBit V 1 2 3 4 5 6 0)
  exact ⟨w,fun i m => ((hw _).mp m).1,fun t =>
    (hw _).trans (and_iff_right_of_imp (pair_bit_nat sl))⟩

theorem paired_single (pa : Paired V π ρ e l w) (pb : Paired V π ρ e l u) : w = u :=
  V.laws.ext _ _ fun t => (pa t).trans (pb t).symm

def PairReader (V : ZFCModel.{0}) (S π ρ Y G H : V.obj) :=
  (∀ w, V.mem w Y ↔ ∃ e l, ChartInput V S π ρ w e l) ∧
  (∃ A, V.Map G Y A) ∧ (∃ B, V.Map H Y B) ∧
  ∀ w, V.mem w Y → ChartInput V S π ρ w (V.app G w) (V.app H w)

def PairRule (V : ZFCModel.{0}) (π ρ nul one' A B w e l : V.obj) :=
  V.mem e A ∧ V.mem l B ∧ ∀ t, V.mem t w ↔ PairBit V π ρ nul one' e l t

theorem dPairRule (V : ZFCModel.{0}) (π ρ nul one' A B w e l : Nat) :
    V.D (fun z => PairRule V (z π) (z ρ) (z nul) (z one') (z A) (z B) (z w) (z e) (z l)) := by
  unfold PairRule
  repeat' first | apply dPairBit | apply D.both | apply D.every | apply D.iff | apply D.atom

theorem pair_reader (sl : Slots V J Q B π ρ) (S : V.obj) :
    ∃ Y G H, PairReader V S π ρ Y G H := by
  obtain ⟨A,hA⟩ := V.map_space V.omega V.omega
  obtain ⟨T,hT⟩ := V.map_space V.omega S
  let env := push π (push ρ (push V.empty (push V.one (push A (V.env T)))))
  let R := PairRule V π ρ V.empty V.one A T
  have spec (w e l) : R w e l ↔ ChartInput V S π ρ w e l :=
    and_congr (hA e) (and_congr (hT l) Iff.rfl)
  obtain ⟨Y,hY⟩ := V.cut (V.power V.omega) env (fun z => ∃ e l,
    PairRule V (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 0) e l)
    (D.some (D.some (dPairRule V 3 4 5 6 7 8 2 1 0)))
  have inY (w) : V.mem w Y ↔ ∃ e l, ChartInput V S π ρ w e l := by
    refine (hY w).trans ⟨fun ⟨_,e,l,h⟩ => ⟨e,l,(spec w e l).mp h⟩,?_⟩
    rintro ⟨e,l,h⟩
    exact ⟨(V.laws.power_spec _ _).mpr (fun t m => pair_bit_nat sl ((h.2.2 t).mp m)),
      e,l,(spec w e l).mpr h⟩
  obtain ⟨r,hr⟩ := V.relate Y A env (fun z => ∃ l,
    PairRule V (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 0) (z 1) l)
    (D.some (dPairRule V 6 7 8 9 10 11 1 2 0))
  obtain ⟨G,mg,sg⟩ := select hr (by
    intro w mw
    obtain ⟨e,l,h⟩ := (inY w).mp mw
    exact ⟨e,(hA e).mpr h.1,l,(spec _ _ _).mpr h⟩)
  obtain ⟨t,ht⟩ := V.relate Y T (push G env) (fun z => ∃ e, V.atPair (z 2) (z 0) e ∧
    PairRule V (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 0) e (z 1))
    (D.some ((D.atPair V 6 1 0).both (dPairRule V 7 8 9 10 11 12 1 0 2)))
  obtain ⟨H,mh,sh⟩ := select ht (by
    intro w mw
    obtain ⟨l,h⟩ := sg _ mw
    have rule : R w (V.app G w) l := h
    exact ⟨l,rule.2.1,_,(mg.2 _ mw).2,rule⟩)
  refine ⟨Y,G,H,inY,⟨_,mg⟩,⟨_,mh⟩,fun w mw => ?_⟩
  obtain ⟨e,ee,h⟩ := sh _ mw
  change V.atPair G w e at ee
  rw [map_at mg ee]
  exact (spec _ _ _).mp h

theorem pair_recover {G : V.obj} (sl : Slots V J Q B π ρ) (hs : ∀ x, V.mem x S ↔ SignedCut V x)
    (rd : PairReader V S π ρ Y G H) (data : ChartInput V S π ρ w e l) :
    V.mem w Y ∧ V.app G w = e ∧ V.app H w = l := by
  have m := (rd.1 w).mpr ⟨e,l,data⟩
  exact ⟨m,paired_unique sl hs (rd.2.2.2 _ m) data⟩

end
end IU11122

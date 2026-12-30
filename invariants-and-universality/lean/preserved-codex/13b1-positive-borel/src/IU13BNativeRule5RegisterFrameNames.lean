import IU13BNativeRule5RegisterFrame
import IU13BNativeRule5RegisterHistoryMark

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
open HistoryMark
namespace Frame
variable {V : ZFCModel.{0}}

/-- The node marker and frame test may use the same reserved
address in their separate local name packets. δ is global. -/
theorem dictionaries {Var Global z u δ : V.obj}
    (zw : V.mem z V.omega) (uw : V.mem u V.omega)
    (zv : ∀ i, ¬ V.atPair Var z i) (uv : ∀ i, ¬ V.atPair Var u i)
    (zg : ∀ x, ¬ V.atPair Global z x) (ug : ∀ x, V.atPair Global u x ↔ x = δ)
    (vars : ∀ i, V.mem i V.omega → ∃ j, V.mem j V.omega ∧
      (∀ n, V.atPair Var j n ↔ n = i) ∧ ∀ y, ¬ V.atPair Global j y) (τ : V.obj) :
    Variables V Var (names V z τ) Global ∧
      Constant V Var (names V z τ) Global δ ∧ Constant V Var (names V z τ) Global τ := by
  have uz : u ≠ z := fun e => zg _ (e ▸ (ug _).mpr rfl)
  refine ⟨?_,⟨u,uw,uv,?_⟩,z,zw,zv,?_⟩
  · intro i iw
    obtain ⟨j,jw,v,f⟩ := vars _ iw
    refine ⟨j,jw,v,fun x hx => ?_,f⟩
    have e := (name_read.mp hx).1
    exact zv i (e ▸ (v _).mpr rfl)
  · intro x
    exact ⟨fun h => h.elim (fun a => (uz (name_read.mp a).1).elim) (ug _).mp,
      fun e => .inr ((ug _).mpr e)⟩
  · intro x
    exact ⟨fun h => h.elim (fun a => (name_read.mp a).2) (fun a => (zg _ a).elim),
      fun e => .inl (name_read.mpr ⟨rfl,e⟩)⟩

/-- A simultaneous concrete allocation. Variables start at 2,
the local name has address 0, and the fixed name δ has address 1. -/
theorem allocate (V : ZFCModel.{0}) (δ : V.obj) :
    ∃ Var Global, (∀ i, ¬ V.atPair Var V.empty i) ∧
      (∀ i, V.atPair Var V.two i ↔ i = V.empty) ∧
      (∀ x, ¬ V.atPair Global V.empty x) ∧ (∀ x, ¬ V.atPair Global V.two x) ∧
      ∀ τ, Variables V Var (names V V.empty τ) Global ∧
        Constant V Var (names V V.empty τ) Global δ ∧ Constant V Var (names V V.empty τ) Global τ := by
  obtain ⟨Var,r⟩ := V.relate V.omega V.omega (V.env V.empty)
    (fun s => ∃ n, n = V.succ (s 1) ∧ s 0 = V.succ n) (by sets16410)
  let G := names V V.one δ
  have uncode {a i : V.obj} (h : V.atPair Var a i) :
      V.mem i V.omega ∧ a = V.succ (V.succ i) := by
    obtain ⟨x,y,xw,yw,e⟩ := r.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    obtain ⟨n,hn,ha⟩ := (r.2 _ _ xw yw).mp h
    change n = V.succ i at hn
    exact ⟨yw,hn ▸ ha⟩
  have zw := V.laws.infinity.1.1
  have ow := V.laws.infinity.1.2 _ zw
  have key (i : V.obj) (iw : V.mem i V.omega) :
      V.succ (V.succ i) ≠ V.one := fun e =>
    V.succ_ne _ (V.succ_inj (V.laws.infinity.1.2 _ iw) zw e)
  have vars (i : V.obj) (iw : V.mem i V.omega) : ∀ j,
      V.atPair Var (V.succ (V.succ i)) j ↔ j = i := by
    intro j
    constructor
    · intro a
      obtain ⟨jw,e⟩ := uncode a
      exact (V.succ_inj iw jw (V.succ_inj (V.laws.infinity.1.2 _ iw)
        (V.laws.infinity.1.2 _ jw) e)).symm
    · rintro rfl
      exact (r.2 _ _ (V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ iw)) iw).mpr ⟨_,rfl,rfl⟩
  have zv : ∀ i, ¬ V.atPair Var V.empty i := fun _ a => V.succ_ne _ (uncode a).2.symm
  have uv : ∀ i, ¬ V.atPair Var V.one i := fun _ a => key _ (uncode a).1 (uncode a).2.symm
  have zg : ∀ x, ¬ V.atPair G V.empty x := fun _ a => V.succ_ne _ (name_read.mp a).1.symm
  have ug : ∀ x, V.atPair G V.one x ↔ x = δ := fun _ =>
    ⟨fun a => (name_read.mp a).2,fun e => name_read.mpr ⟨rfl,e⟩⟩
  exact ⟨Var,G,zv,vars _ zw,zg,fun _ a => key _ zw (name_read.mp a).1,
    dictionaries zw ow zv uv zg ug (fun i iw =>
      ⟨_,V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ iw),vars _ iw,
        fun _ a => key _ iw (name_read.mp a).1⟩)⟩

end Frame
end IU13B1.RankClock.Rule5

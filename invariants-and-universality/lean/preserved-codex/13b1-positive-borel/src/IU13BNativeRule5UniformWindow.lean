import IU13BNativeRule5UniformCompile
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5.Frame.Uniform
open Scope
variable {V : ZFCModel.{0}} {P Raw k X F Nm Var Global : V.obj}

private theorem coord {A x y : V.obj} (h : V.atPair A x y) :
    V.mem y (V.sUnion (V.sUnion A)) := by
  have p : V.mem (V.pair x y) (V.sUnion A) :=
    (V.laws.union_spec _ _).mpr ⟨_,h,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
  exact (V.laws.union_spec _ _).mpr ⟨_,p,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩

/-- Collect the actual universe and evaluator pairs for all admissible
moving ranks. No closure of the supplied table is required. -/
theorem window {δ θ Tower : V.obj} (w : levels V θ Tower) (Sats : V.obj) :
    ∃ X, ∀ U S, V.atPair X U S ↔
      ∃ β, V.mem (V.succ β) (V.succ θ) ∧ V.mem δ β ∧
        V.atPair Sats (V.succ β) S ∧ U = V.app Tower (V.succ β) := by
  obtain ⟨_,m⟩ := w.1
  obtain ⟨X,r⟩ := V.relate (V.sUnion (V.sUnion Tower)) (V.sUnion (V.sUnion Sats))
    (push (V.succ θ) (push δ (push Sats (V.env Tower))))
    (fun s => ∃ β ν, ν = V.succ β ∧ V.mem ν (s 2) ∧ V.mem (s 3) β ∧
      V.atPair (s 4) ν (s 1) ∧ V.atPair (s 5) ν (s 0)) (by sets16410)
  change V.Rel _ _ X (fun U S => ∃ β ν, ν = V.succ β ∧ V.mem ν (V.succ θ) ∧
    V.mem δ β ∧ V.atPair Sats ν S ∧ V.atPair Tower ν U) at r
  refine ⟨X,fun U S => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨_,_,u,s,e⟩ := r.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    obtain ⟨β,_,rfl,bt,db,sat,y⟩ := (r.2 _ _ u s).mp h
    exact ⟨β,bt,db,sat,(map_at m y).symm⟩
  rintro ⟨β,bt,db,sat,rfl⟩
  have y := (m.2 _ bt).2
  exact (r.2 _ _ (coord y) (coord sat)).mpr ⟨β,_,rfl,bt,db,sat,y⟩

theorem stock {U Par Stamp q K PowerP Child Masks EncName namedδ δ : V.obj}
    (dict : Dictionary V U Var Nm Global Par Stamp q K PowerP Child Masks EncName namedδ δ)
    (valid : ∀ U S, V.atPair X U S → ∀ j x, V.atPair Nm j x ∨ V.atPair Global j x → V.mem x U) :
    Stock V X Var Nm Global Par Stamp q K PowerP Child Masks EncName namedδ δ := by
  have good (x) (n : Named V U Var Nm Global x) : Available V X Var Nm Global x := by
    obtain ⟨j,_,_,r⟩ := n.2
    exact ⟨fun _ _ us => valid _ _ us j _ ((r _).mpr rfl),n.2⟩
  exact ⟨good _ dict.om,good _ dict.ze,good _ dict.on,good _ dict.par,good _ dict.vr,good _ dict.st,
    good _ dict.qq,good _ dict.kk,good _ dict.pw,good _ dict.ch,good _ dict.ma,good _ dict.en,
    good _ dict.nd,good _ dict.dd,fun i iq => good _ (dict.indices i iq)⟩

theorem largest_read {θ W β δ : V.obj} (o : V.Ordinal θ) (w : levels V θ W)
    (bt : V.mem (V.succ β) (V.succ θ)) :
    sharpClassSat V.mem (fun y => V.mem y (V.app W (V.succ β))) (V.env δ) nativeLargestFormula ↔
      ∀ r, sharpClassSat V.mem (fun y => V.mem y (V.app W (V.succ β))) r nativeLargestFormula :=
  ⟨fun _ => native_largest_formula_realized o w bt,fun a => a _⟩

theorem inside_read {θ W β δ τ q h : V.obj} (o : V.Ordinal θ) (w : levels V θ W)
    (bt : V.mem (V.succ β) (V.succ θ)) :
    (Below V (V.app W (V.succ β)) δ ∧ Below V (V.app W (V.succ β)) τ ∧
      ∀ i, V.mem i q → Below V (V.app W (V.succ β)) (V.app h i)) ↔
    (V.mem δ (V.app W β) ∧ V.mem τ (V.app W β) ∧
      ∀ i, V.mem i q → V.mem (V.app h i) (V.app W β)) :=
  and_congr (native_inside_value_iff o w bt) (and_congr (native_inside_value_iff o w bt)
    (native_inside_prefix_iff o w bt))

end IU13B1.RankClock.Rule5.Frame.Uniform

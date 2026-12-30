import B2MoveProjection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

open StemCode Rise
variable {π A U D H L R Q K Z P F : V.obj}

def matrixStock (V : ZFCModel.{0}) (Q H : V.obj) :=
  V.pair (V.pair (C V) (V.power (C V))) (V.pair (V.power Q) (V.power H))

structure carriesGames (V : ZFCModel.{0}) (I : V.obj → Prop) (Q H : V.obj) : Prop where
  realPairs : V.Product (C V) (C V) Q
  matrices : V.Product Q Q H
  inner : SharpActualInnerZF V I
  bank : I (matrixStock V Q H)

variable {I : V.obj → Prop}

theorem SharpActualInnerZF.pairFields (h : SharpActualInnerZF V I) (z : I (V.pair x y)) :
    I x ∧ I y :=
  ⟨h.transitive _ _ z ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    h.transitive _ _ z ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

theorem carriesGames.fields (w : carriesGames V I Q H) :
    I (C V) ∧ I (V.power (C V)) ∧ I (V.power Q) ∧ I (V.power H) := by
  have a := w.inner.pairFields w.bank
  have b := w.inner.pairFields a.1
  exact ⟨b.1,b.2,w.inner.pairFields a.2⟩

theorem carriesGames.all_reals (w : carriesGames V I Q H) : ∀ x, V.mem x (C V) → I x :=
  fun _ m => w.inner.transitive _ _ w.fields.1 m

theorem carriesGames.all_subsets (w : carriesGames V I Q H) (m : V.sub B (C V)) : I B :=
  w.inner.transitive _ _ w.fields.2.1 ((V.laws.power_spec _ _).mpr m)

theorem carriesGames.all_games (w : carriesGames V I Q H)
    (m : ∀ t, V.mem t R → ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ t = V.ordered x y) : I R :=
  w.inner.transitive _ _ w.fields.2.2.1
    ((V.laws.power_spec _ _).mpr fun t i => (w.realPairs _).mpr (m t i))

theorem carriesGames.all_matrices (w : carriesGames V I Q H)
    (m : matrixOn V π B Q R) : I R :=
  w.inner.transitive _ _ w.fields.2.2.2
    ((V.laws.power_spec _ _).mpr fun t i => (w.matrices _).mpr (m.1 t i))

def projectedInside (V : ZFCModel.{0}) (I : V.obj → Prop) (π Q : V.obj)
    (P : V.obj → V.obj → Prop) :=
  ∃ B W, BorelC V B ∧ matrixOn V π B Q W ∧ I B ∧ I W ∧
    ∀ x y, V.mem x (C V) → V.mem y (C V) → (P x y ↔ projectFrom V I W x y)

theorem carriesGames.sigma_iff (w : carriesGames V I Q H) (π : V.obj) (p : V.obj → V.obj → Prop) :
    sigmaTwoPair V π p ↔ projectedInside V I π Q p := by
  constructor
  · rintro ⟨B,b,r⟩
    obtain ⟨W,d⟩ := matrix_build w.realPairs π B
    have a := w.all_matrices d
    exact ⟨B,W,b,d,w.all_subsets b.1,a,fun x y i j => (r x y i j).trans
      (d.agrees w.inner w.fields.1 a _ _ i j).symm⟩
  rintro ⟨B,W,b,d,_,a,r⟩
  exact ⟨B,b,fun x y i j => (r x y i j).trans (d.agrees w.inner w.fields.1 a _ _ i j)⟩

end IU13B2.Dyadic.InternalTree.Loom

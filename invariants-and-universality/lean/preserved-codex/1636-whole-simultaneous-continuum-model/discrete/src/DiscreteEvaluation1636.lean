import DiscreteCarrier1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Discrete
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
open BorelHosts (Family Event)
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {D' : Tree V} {T' : Circle V}
variable {g h v R' S' : V.obj}

variable (C : Cube G I)

abbrev channel (_C : Cube G I) := cross V I G.carrier

def sample (_C : Cube G I) (f t i : V.obj) := point G (V.ev f t) i

theorem sample_at (m : V.Map f Z C.H.carrier) (a : V.mem t Z) (i : V.obj) :
    sample C f t i = C.get (Point.mk _ (m.2 _ a).1) i := by
  unfold sample
  rw [ev_map m a]

theorem sampleDF (C : Cube G I) (f i : V.obj) {u : 𝒳 → V.obj} (a : DF 𝒞 u) :
    DG 𝒞 (fun t => sample C f (u t) i) :=
  DG.read (((DF.const _ f).ev a).ev (DF.const _ i))

theorem sample_bit (m : V.Map f Z C.H.carrier)
    (e : Bits V.toSets Z A (channel C) (V.app f))
    (l : V.mem i I) (b : V.mem y G.carrier) :
    Event V Z A (fun t => (sample C f t i).v = y) := by
  have u : Event V Z A (fun t => V.atPair (V.app f t) i y) := e _ (pair_mem l b)
  refine u.congr fun t a => ?_
  rw [pair_iff ((C.carrier _).mp (m.2 _ a).1) l,sample_at C m a,Cube.get]
  exact iff_of_eq (congrArg (fun x => x = y) (point_v ((C.carrier _).mp (m.2 _ a).1) l).symm)

theorem observe (w : V.AtMost G.carrier V.omega) (r : Family V Z A)
    (m : V.Map f Z C.H.carrier) (n : V.Map g Z C.H.carrier)
    (e : Bits V.toSets Z A (channel C) (V.app f)) (d : Bits V.toSets Z A (channel C) (V.app g))
    (l : V.mem i I) (u : V.mem j I)
    (φ : Point G → Point G → Point G)
    (p : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {a b : 𝒳 → Point G}, DG 𝒞 a → DG 𝒞 b →
      DG 𝒞 (fun t => φ (a t) (b t))) (y : V.obj) :
    Event V Z A (fun t => (φ (sample C f t i) (sample C g t j)).v = y) := by
  have h : Event V Z A (fun t => ∃ a, V.mem a G.carrier ∧ ∃ b, V.mem b G.carrier ∧
      (sample C f t i).v = a ∧ (sample C g t j).v = b ∧
      (φ (Point.read G a) (Point.read G b)).v = y) := by
    apply r.some w
    · intro _ _ _ _ a t
      apply DP.some
      exact (DP.mem (DF.here _) (DF.const _ _)).both
        ((DP.eq (sampleDF C f i t.up).val a.up).both
        ((DP.eq (sampleDF C g j t.up).val (DF.here _)).both
        (DP.eq (p (DG.read a.up) (DG.read (DF.here _))).val (DF.const _ _))))
    intro a ha
    apply r.some w
    · intro _ _ _ _ b t
      exact (DP.eq (sampleDF C f i t).val (DF.const _ _)).both
        ((DP.eq (sampleDF C g j t).val b).both
        (DP.eq (p (DG.const _ _) (DG.read b)).val (DF.const _ _)))
    exact fun b hb => r.both (sample_bit C m e l ha)
      (r.both (sample_bit C n d u hb) (constant r _))
  refine h.congr (fun t _ => ⟨?_,?_⟩)
  · rintro ⟨_,_,_,_,rfl,rfl,q⟩
    rwa [Point.read_v,Point.read_v] at q
  intro q
  exact ⟨_,(sample C f t i).mem,_,(sample C g t j).mem,rfl,rfl,
    by rw [Point.read_v,Point.read_v];exact q⟩

end Discrete
end Interval
end IU1636.Relative

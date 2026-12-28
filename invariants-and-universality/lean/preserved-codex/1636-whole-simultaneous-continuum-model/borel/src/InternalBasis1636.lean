import InternalUnion1636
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
namespace BorelHosts
open IU1634.Native.Palette (pair_of)
open Syntax.LMSW (Square Algebra ClosedSet agrees)
variable {U W F L M H : V.obj}

def Safe (V : ZFCModel.{0}) (A i x y : V.obj) :=
  ∀ u v, V.mem u (V.power V.omega) → V.mem v (V.power V.omega) →
    agrees V.toSets i x u → agrees V.toSets i y v → ¬ V.atPair A u v

theorem safeDP (V : ZFCModel.{0}) (A : V.obj) : Internal3 V (Safe V A) := by
  intro B J i x y h b c
  have d {B : Type} {J : V.Ctx B} {s x u : B → V.obj} (a : DF J s) (b : DF J x) (c : DF J u) :
      DP J (fun z => agrees V.toSets (s z) (x z) (u z)) := by
    apply DP.every
    exact (DP.mem (DF.here _) a.up).imp
      ((DP.mem (DF.here _) b.up).iff (DP.mem (DF.here _) c.up))
  apply DP.every
  apply DP.every
  apply DP.imp (DP.mem (DF.here _).up (DF.const _ _))
  apply DP.imp (DP.mem (DF.here _) (DF.const _ _))
  apply DP.imp (d h.up.up b.up.up (DF.here _).up)
  apply DP.imp (d h.up.up c.up.up (DF.here _))
  exact DP.neg (DP.atPair (DF.const _ A) (DF.here _).up (DF.here _))

def Box (V : ZFCModel.{0}) (A i x y u v : V.obj) :=
  Safe V A i x y ∧ agrees V.toSets i x u ∧ agrees V.toSets i y v

variable {g₀ g₁ : V.obj → V.obj}

theorem boxDP (V : ZFCModel.{0}) (A : V.obj) {B : Type} {J : V.Ctx B}
    {i x y u v : B → V.obj} (a : DF J i) (b : DF J x) (c : DF J y) (d : DF J u) (e : DF J v) :
    DP J (fun z => Box V A (i z) (x z) (y z) (u z) (v z)) := by
  apply DP.both (safeDP V A a b c)
  apply DP.both
  · apply DP.every
    exact (DP.mem (DF.here _) a.up).imp
      ((DP.mem (DF.here _) b.up).iff (DP.mem (DF.here _) d.up))
  apply DP.every
  exact (DP.mem (DF.here _) a.up).imp
    ((DP.mem (DF.here _) c.up).iff (DP.mem (DF.here _) e.up))

theorem trim (hi : V.mem i V.omega) (x : V.obj) :
    ∃ y, (V.sub y V.omega ∧ IU16410.FiniteSet V y) ∧ agrees V.toSets i y x := by
  obtain ⟨y,s⟩ := V.defineSet i (fun j => V.mem j x) (by cells1634)
  have sub : V.sub y i := fun _ u => ((s _).mp u).1
  exact ⟨y,⟨fun _ u => V.omega_ord.1 _ hi _ (sub _ u),finite_of_le (sub_bound sub) hi⟩,
    fun _ u => (s _).trans (and_iff_right u)⟩

theorem basis (a : ClosedSet V.toSets (V.power V.omega) A)
    (u : V.mem x (V.power V.omega)) (v : V.mem y (V.power V.omega))
    (e : ∀ s, V.mem s F ↔ V.sub s V.omega ∧ IU16410.FiniteSet V s) :
    ¬V.atPair A x y ↔ ∃ i, V.mem i V.omega ∧ ∃ b, V.mem b F ∧
      ∃ c, V.mem c F ∧ Box V A i b c x y := by
  constructor
  · intro m
    obtain ⟨i,hi,w⟩ := a _ _ u v m
    obtain ⟨b,hb,s⟩ := trim hi x
    obtain ⟨c,hc,t⟩ := trim hi y
    refine ⟨i,hi,b,(e _).mpr hb,c,(e _).mpr hc,?_,s,t⟩
    intro p q hp hq d f
    exact w _ _ hp hq (fun j hj => (s _ hj).symm.trans (d j hj))
      (fun j hj => (t _ hj).symm.trans (f j hj))
  rintro ⟨i,_,b,_,c,_,w,d,f⟩
  exact w _ _ u v d f

theorem Family.box (c : Family V Z C) (d : InternalFn V g₀) (e : InternalFn V g₁)
    (a : Reads V Z C g₀) (b : Reads V Z C g₁)
    (hi : V.mem i V.omega) (x y : V.obj) (A : V.obj) :
    Event V Z C (fun t => Box V A i x y (g₀ t) (g₁ t)) := by
  by_cases s : Safe V A i x y
  · exact (c.both (c.prefix d a hi x) (c.prefix e b hi y)).congr
      (fun _ _ => (and_iff_right s).symm)
  exact c.none.congr (fun _ _ => by simp only [Box,s,false_and])

end BorelHosts
end IU1636.Relative

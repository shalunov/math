import ProjectedClimb1636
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

def Ladder (V : ZFCModel.{0}) (l : V.obj) :=
  Rises V V.omegaOne l ∧ ∀ i, V.mem i V.omegaOne → Limit V (V.ev l i)

def Sealed (l₀ : Layer P Q) (o a p w _t b : V.obj) :=
  Limit V b ∧ RangeBelow l₀ o a p w b b

variable (l₀ : Layer P Q) (v : Scale V) (c : Coded V P) (d : Coded V Q)
    (cl : ClosedAt Q V.omegaOne) (u : Misses P (doubleMark P o a V.omegaTwo V.omegaTwo) p)
include v c d cl u

theorem reach : Advance Q (RangeBelow l₀ o a p) := by
  refine ⟨rangeDP l₀ c d _ _ _,fun _ _ hq ht => advance l₀ v c d cl ht hq u,?_,?_⟩
  · intro w r x y l g z i j s t
    exact g _ _ _ s (t.trans l)
  intro w x y z hy xy g r i j rp rw ix
  exact g _ _ _ rp rw ((inf_two V).1.1.2.1 _ hy _ xy _ ix)

theorem reach_limit : Advance Q (Sealed l₀ o a p) := by
  constructor
  · intro W J w _ b x _ y
    apply DP.both _ (rangeDP l₀ c d o a p x y y)
    unfold Limit
    apply DP.both
    · apply DP.some
      exact DP.mem (DF.here _) y.up
    apply DP.every
    apply DP.imp (DP.mem (DF.here _) y.up)
    apply DP.some
    exact (DP.mem (DF.here _) y.up.up).both (DP.mem (DF.here _).up (DF.here _))
  · intro q A hq ha
    obtain ⟨w,L,r,l,h⟩ := climb d cl (reach l₀ v c d cl u) hq ha V.omega_ord
      (sub_bound (inf_sub (inf_one V)))
    obtain ⟨b,hb,g,m,y⟩ := supremum l
    have i := V.laws.infinity.1.1
    refine ⟨w,b,r,hb,(inf_two V).1.1.2.1 _ hb _ (m _ i) _ (h _ i).1,g,?_⟩
    intro z x t zp zw xb ht k
    obtain ⟨j,hj,xj⟩ := y _ xb
    have sj := V.laws.infinity.1.2 _ hj
    exact (inf_two V).1.1.2.1 _ hb _ (m _ sj) _ ((h _ sj).2.2 j
      ((V.mem_succ _ _).mpr (.inr rfl)) z x t zp zw xj ht k)
  · exact fun i h => ⟨h.1,(reach l₀ v c d cl u).down i h.2⟩
  exact fun _ _ h => h

def Captured (l₀ : Layer P Q) (o a D z : V.obj) :=
  ∃ L, V.mem L D ∧ ∀ i, V.mem i V.omegaOne →
    RangeBelow l₀ o a z (l₀.top z) (V.ev L i) (V.ev L i)

theorem capture (hp : P.valid p) (hD : ∀ L, Ladder V L → V.mem L D) :
    ∃ z, Refines P z p ∧ Captured l₀ o a D z := by
  obtain ⟨w,L,lo,r,h⟩ := climb d cl (reach_limit l₀ v c d cl u) (l₀.valid _ hp)
    (zero_two V) (inf_one V).1.1 (V.refl_bound _)
  obtain ⟨z,l,e⟩ := l₀.lift _ _ hp lo
  refine ⟨z,l,L,hD _ ⟨r,fun _ i => (h _ i).2.1.1⟩,?_⟩
  intro i hi
  rw [e]
  exact fun t x y tz => (h _ hi).2.1.2 t x y (tz.trans l)

omit v cl u in
theorem capturedDP (o a D : V.obj) : DP (singleC V) (Captured l₀ o a D) := by
  apply DP.some
  apply DP.both (DP.mem (DF.here _) (DF.const _ _))
  apply DP.every
  apply DP.imp (DP.mem (DF.here _) (DF.const _ _))
  have x := (DF.here (singleC V)).up.ev (DF.here _)
  have i := (DF.input V).up.up
  apply DP.every
  apply DP.every
  apply DP.every
  apply DP.imp (refinesDP c (DF.here _).up.up i.up.up.up)
  apply DP.imp (refinesDP d (l₀.formula (DF.here _).up.up) (l₀.formula i.up.up.up))
  apply DP.imp (DP.mem (DF.here _).up x.up.up.up)
  apply DP.imp (DP.mem (DF.here _) (DF.const _ _))
  exact (markDP c o a (DF.here _).up.up (DF.here _).up (DF.here _)).imp (DP.mem (DF.here _) x.up.up.up)

end IU1636.Relative

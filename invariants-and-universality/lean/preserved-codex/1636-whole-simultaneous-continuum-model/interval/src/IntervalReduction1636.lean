import IntervalTransfer1636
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
variable {U W F L M H I J E N u w z n m d e : V.obj}

namespace Multiplication
variable {μ ν : V.obj → V.obj → V.obj}

theorem powerAssoc (m : Binary V μ) (b : OnSet V X μ) (a : Assoc V X μ)
    (t : ∀ x, V.mem x Y → V.Map x I X) : Assoc V Y (powerOp V I μ) := by
  have p {x y} (u : V.Map x I X) (v : V.Map y I X) : V.Map (powerOp V I μ x y) I X :=
    vector (opFn m x y) fun _ ht => b (ev_mem u ht) (ev_mem v ht)
  intro x y z hx hy hz
  have l := t x hx
  have r := t y hy
  have f := t z hz
  apply ev_ext (p (p l r) f) (p l (p r f))
  intro i hi
  rw [powerVal m b (p l r) f hi,powerVal m b l (p r f) hi,powerVal m b l r hi,powerVal m b r f hi]
  exact a (ev_mem l hi) (ev_mem r hi) (ev_mem f hi)

def silent (V : ZFCModel.{0}) (I o : V.obj) := vec V I fun _ => o

theorem constDF (V : ZFCModel.{0}) (o : V.obj) : InternalFn V fun _ => o :=
  fun _ => DF.const _ o

theorem silent_at (h : V.mem o X) (hi : V.mem i I) : V.ev (silent V I o) i = o :=
  read (constDF V o) (fun _ _ => h) hi

theorem powerZero (m : Binary V μ) (b : OnSet V X μ) (a : Zero V X μ o)
    (t : ∀ x, V.mem x Y → V.Map x I X) (z : V.mem (silent V I o) Y) :
    Zero V Y (powerOp V I μ) (silent V I o) := by
  have p {x y} (u : V.Map x I X) (v : V.Map y I X) : V.Map (powerOp V I μ x y) I X :=
    vector (opFn m x y) fun _ ht => b (ev_mem u ht) (ev_mem v ht)
  refine ⟨z,?_⟩
  intro x hx
  have h := t _ hx
  have r := t _ z
  constructor
  · apply ev_ext (p r h) r
    intro i hi
    rw [powerVal m b r h hi,silent_at a.1 hi]
    exact (a.2 _ (ev_mem h hi)).1
  apply ev_ext (p h r) r
  intro i hi
  rw [powerVal m b h r hi,silent_at a.1 hi]
  exact (a.2 _ (ev_mem h hi)).2

theorem Seed.zero_mem {s : Seed V} (h : s.Has Y) : V.mem (silent V (grid V) s.o) Y := by
  have e : silent V (grid V) s.o = s.zeroP V.empty := by
    apply ev_ext (vector (constDF V s.o) (fun _ _ => s.zero.1)) (s.zeroP_map V.empty)
    intro i hi
    change V.ev (silent V (grid V) s.o) i = _
    rw [silent_at s.zero.1 hi,s.zeroP_at _ hi]
    split <;> rfl
  exact e.symm ▸ h.zeroP _ (zero_two V)

def Ambient (V : ZFCModel.{0}) (U : V.obj) :=
  ∀ H, V.mem H U → Semi V H ∧ V.AtMost (obj V H) V.omegaTwo

/-- General omission for small subpowers of any multiplicative obstruction.
The second operation can enforce additive closure in an expanded signature. -/
theorem omit_subpower (g : Guesses V D) (u : ScaleAt V T) (a : Ambient V U)
    (small : ¬ V.AtMost T U) (s : Seed V) (d : Binary V ν) (c : OnSet V s.X ν) :
    ∃ Y, V.AtMost Y V.omegaTwo ∧ (∀ x, V.mem x Y → V.Map x (grid V) s.X) ∧
      V.mem (silent V (grid V) s.o) Y ∧ OnSet V Y s.prod ∧ OnSet V Y (powerOp V (grid V) ν) ∧
      ∀ H, V.mem H U → ∀ f, ¬Embeds V Y s.prod H f := by
  by_contra no
  apply small
  apply (tasks V).bound g u (fun _ h => eight_low (a _ h).2) (fun _ h => excludes (a _ h).1)
  intro F
  let q := {s with F := F}
  obtain ⟨Y,b,v,l,m,n⟩ := q.generate d c
  obtain ⟨H,h,f,r⟩ : ∃ H, V.mem H U ∧ ∃ f, Embeds V Y q.prod H f := by
    by_contra bad
    exact no ⟨Y,v,l,Seed.zero_mem (s:=q) b,m,n,fun _ h _ w => bad ⟨_,h,_,w⟩⟩
  exact ⟨H,h,q.send f,q.sendDF f (DF.input V),q.transfer b m r⟩

end Multiplication
end Interval
end IU1636.Relative

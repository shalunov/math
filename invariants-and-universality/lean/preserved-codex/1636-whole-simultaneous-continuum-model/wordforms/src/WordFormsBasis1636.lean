import WordFormsDecode1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace WordForms
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
open Adic (Data Completion Coherent SequenceD)
variable {F : Factorial V} {R : Presentation V D.carrier}
variable {L : Completion F P₁} {d : Data P₁} {a b c : Point L.H}
open Resolution (Integers)
open Heisenberg (powers_measurable Twist null col both)
open Rational (span span_group)
open Summands (compose)
variable {Z' : Integers V} {L' : Rational.Line V} {W : Sparse.Sum Z'.G I}
variable {P : Presentation V I} {Q : Presentation V Z'.G.carrier}
  {N : Presentation V W.H.carrier}
open AdicWord (Graph CompatibleWords Lattice Assignment Section projection)
variable {s : Assignment P P₁} {t : Assignment Q' P₂}
variable {L : Rational.Line V} {A₁ : Presentation V L.H.carrier} {φ : Bilinear G L.H G}

structure Frame (G : GroupCode V) where
  I : V.obj
  free : Free (part G I)
  spans : ∀ x : Point G, ∃ n : V.N, 0 < n ∧ Hull (part G I) (power x n)

theorem frame (g : Abelian G) : Nonempty (Frame G) := by
  obtain ⟨I,_,a,t⟩ := denominators g
  exact ⟨⟨I,a,t⟩⟩

theorem determine (B : Frame G) (a : Abelian H) (c : Clear H)
    (p q : Arrow G H) (e : ∀ i, part G B.I i → p.val i = q.val i) (x : Point G) :
    p.val x = q.val x := by
  obtain ⟨n,h,v⟩ := B.spans x
  apply Rational.cancel a c h
  rw [←p.pow,←q.pow]
  exact hull_le (Rational.equalizer p q) e _ v

def tag (p : Arrow H G) (r : V.obj) (x : Point H) := V.ordered (p.val x).v (V.ev r x.v)

theorem lift (U : CompatibleWords L (projection P₁)) (a : Abelian H)
    (B : Frame H) (p : Arrow H G) (k : V.Map f H.carrier (Tag V)) :
    ∃ q : Arrow H U.H, (∀ x, U.record.val (q.val x) = p.val x) ∧
      ∀ x, part H B.I x → U.word.val (q.val x) = U.D.T.rat.atom (tag p f x) L.mark := by
  obtain ⟨v,t⟩ := Rational.send a U.D.T.rat.abelian (Rational.div_sum U.D.T.rat L.div)
    B.free (φ:=fun x => U.D.T.rat.atom (tag p f x) L.mark)
    (fun x => U.D.T.rat.atomD ((p.df x).val.ordered ((DF.const _ f).ev x.val)) (DG.const _ _))
  let j := both U.D.U v p
  have d (x : Point H) : U.D.valid (j.val x) := by
    obtain ⟨n,e,z⟩ := B.spans x
    apply U.D.root _ e
    rw [←j.pow]
    apply hull_le (Cosets.Arrow.pull j U.D.subgroup) _ _ z
    intro i h
    have b := U.D.letter (tag p f i) (pair_mem (p.val i).mem (ev_mem k i.mem))
    change U.D.valid (U.D.U.pair (v.val i) (p.val i))
    rw [t i h]
    simpa only [AdicWord.projection,tag,π₀_pair,Point.read_v] using b
  let u (x) := Point.read U.H (j.val x).v
  have h (x) : U.r.val (u x) = j.val x := U.r.back (d x)
  refine ⟨⟨u,fun x => DG.read (j.df x).val,fun x y => U.r.inj
    (by rw [U.r.times,h,h,h,j.times])⟩,?_,?_⟩
  · intro x
    change (col U.D.U).val (U.r.val (u x)) = _
    rw [h]
    exact Heisenberg.col_eq _ _ _
  intro x l
  change (Heisenberg.row U.D.U).val (U.r.val (u x)) = _
  rw [h,←t x l]
  exact Heisenberg.row_eq _ _ _

end WordForms
end Interval
end IU1636.Relative

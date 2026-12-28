import WordFormsRestrict1636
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

variable (U : CompatibleWords L (projection P₁)) (M : CompatibleWords L t)
  (c : Section t) (w : Bilinear G G H)

def corrected (δ : V.obj → V.obj → V.obj) (i j : V.obj) :=
  M.repair c (Point.read M.D.T.rat.H (δ (π₁ V i) (π₁ V j)))
    (w.val (Point.read G (π₀ V i)) (Point.read G (π₀ V j)))

theorem extension (u : w.Borel P₁ P₁ P₂) (δ : V.obj → V.obj → V.obj)
    (h : Decoder M.D.T.m δ) :
    ∃ p : Bilinear U.H U.H M.H, p.Borel U.Q U.Q M.Q ∧
      (∀ x y, M.record.val (p.val x y) = w.val (U.record.val x) (U.record.val y)) ∧
      ∀ i, V.mem i (AdicWord.Index G) → ∀ j, V.mem j (AdicWord.Index G) →
        ∀ x y, U.word.val x = U.D.T.rat.atom i L.mark →
          U.word.val y = U.D.T.rat.atom j L.mark →
          M.word.val (p.val x y) = corrected M c w δ i j := by
  have d : Binary V (fun i j => (corrected M c w δ i j).v) := by
    intro _ _ _ _ i j
    exact (M.repairD c (DG.read (h.df (fieldDF _ true i) (fieldDF _ true j)))
      (w.df (DG.read (fieldDF _ false i)) (DG.read (fieldDF _ false j)))).val
  obtain ⟨b,k,e⟩ := matrix U.D.T M.D.T (corrected M c w δ) d (by
    intro Z A α β a i j
    exact M.repair_plot c a
      (Law.read (h.measurable a (Charts.snd _ _ a i) (Charts.snd _ _ a j)))
      (u a ((projection P₁).regular a i) ((projection P₁).regular a j)))
  have f : Fits U M w b := by
    intro i a j l
    rw [e _ a _ l]
    exact M.repaired c _ _
  obtain ⟨p,o,m,n⟩ := restrict U M f u k
  refine ⟨p,o,n,?_⟩
  intro i a j l x y t v
  rw [m,t,v,e _ a _ l]

theorem prescribed {δ : V.obj → V.obj → V.obj} {a b : V.obj} {x y : Point G}
    {z : Point M.H} (k : δ a b = (M.word.val z).v)
    (l : w.val x y = M.record.val z) :
    corrected M c w δ (V.ordered x.v a) (V.ordered y.v b) = M.word.val z := by
  simp only [corrected,π₀_pair,π₁_pair,Point.read_v,k,l,CompatibleWords.repair,
    M.valid z,↓reduceIte]

end WordForms
end Interval
end IU1636.Relative

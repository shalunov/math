import WordFormsBasis1636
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

theorem table (M : CompatibleWords L t) (h : Decoder M.D.T.m δ)
    (i : V.AtMost G.carrier (V.power V.omega)) (j : V.AtMost D.carrier (V.power V.omega))
    (z : Bilinear G D M.H) :
    ∃ a b, V.Map a G.carrier (Tag V) ∧ V.Map b D.carrier (Tag V) ∧
      ∀ x y, δ (V.ev a x.v) (V.ev b y.v) = (M.word.val (z.val x y)).v := by
  obtain ⟨f,u,m,r⟩ := IU1634.Native.Palette.inverse i
  obtain ⟨g,v,n,s⟩ := IU1634.Native.Palette.inverse j
  let γ (i j) := (M.word.val (z.val (Point.read G (V.ev u i)) (Point.read D (V.ev v j)))).v
  have d : Binary V γ := fun i j => (M.word.df (z.df
    (DG.read ((DF.const _ u).ev i)) (DG.read ((DF.const _ v).ev j)))).val
  obtain ⟨l,k,_,e⟩ := h.read _ (V.refl_bound _) γ d (fun _ _ _ _ => (M.word.val _).mem)
  obtain ⟨a,o,p⟩ := V.func G.carrier (Tag V) (fun i => V.ev l (V.ev f i))
    (by cells1634) (fun _ h => ev_mem k (ev_mem m h))
  obtain ⟨b,q,w⟩ := V.func D.carrier (Tag V) (fun i => V.ev l (V.ev g i))
    (by cells1634) (fun _ h => ev_mem k (ev_mem n h))
  refine ⟨a,b,o,q,fun x y => ?_⟩
  rw [p _ x.mem,w _ y.mem,e _ _ (ev_mem m x.mem) (ev_mem n y.mem)]
  simp only [γ,r _ x.mem,s _ y.mem,Point.read_v]

theorem compare (B : Frame G) (A : Frame H) (a : Abelian D) (c : Clear D)
    (p q : Bilinear G H D)
    (k : ∀ x, part G B.I x → ∀ y, part H A.I y → p.val x y = q.val x y)
    (x : Point G) (y : Point H) : p.val x y = q.val x y :=
  determine B a c (Residue.left p y) (Residue.left q y)
    (fun i h => determine A a c (Residue.right p i) (Residue.right q i) (k i h) y) x

end WordForms
end Interval
end IU1636.Relative

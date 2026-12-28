import WordFormsTags1636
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

theorem universal (U : CompatibleWords L (projection P₁)) (M : CompatibleWords L t)
    (c : Section t) (d : Displays V) (w : Bilinear G G H) (h : w.Borel P₁ P₁ P₂)
    (k : AdicForms.Represents w) :
    ∃ p : Bilinear U.H U.H M.H, p.Borel U.Q U.Q M.Q ∧ AdicForms.Represents p := by
  obtain ⟨δ,j⟩ := Charts.decoder d M.D.T.m
  obtain ⟨p,e,pR,pW⟩ := extension U M c w h δ j
  refine ⟨p,e,?_⟩
  intro X Y x y i l z
  obtain ⟨a,b,r⟩ := k X Y x y i l (Residue.post z M.record)
  obtain ⟨u,v,m,n,o⟩ := table M j i l z
  obtain ⟨B⟩ := frame x
  obtain ⟨A⟩ := frame y
  obtain ⟨α,g,αw⟩ := lift U x B a m
  obtain ⟨β,f,βw⟩ := lift U y A b n
  refine ⟨α,β,fun s t => separate M _ _ ?_ ?_⟩
  · apply compare B A M.D.T.rat.abelian (Rational.clear_sum M.D.T.rat L.clear)
      (Residue.post (Truncation.pull p α β) M.word) (Residue.post z M.word) _ s t
    intro i hi j hj
    exact (pW (tag a u i) (pair_mem (a.val i).mem (ev_mem m i.mem))
      (tag b v j) (pair_mem (b.val j).mem (ev_mem n j.mem))
      _ _ (αw i hi) (βw j hj)).trans (prescribed M c w (o i j) (r i j))
  rw [pR,g,f]
  exact r _ _

end WordForms
end Interval
end IU1636.Relative

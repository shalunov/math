import QuadraticLanguage1636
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
namespace Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}

namespace Free
variable (A' : Free P)

def canonical := vec V V.omega A'.D.gen
theorem canonical_map : V.Map A'.canonical V.omega P.X :=
  vector A'.D.genDF fun _ a => A'.D.gen_mem a
theorem canonical_eq (h : V.mem i V.omega) : V.ev A'.canonical i = A'.D.gen i :=
  read A'.D.genDF (fun _ a => A'.D.gen_mem a) h

def Relator (L E x : V.obj) :=
  ∃ n p i j t, V.mem (datum V n p i j) E ∧ Equations.Valid V L n p ∧ V.mem i n ∧ V.mem j n ∧
    Equations.Reads V L P.X P.O (command P A'.mul) A'.canonical t n p ∧
    x = diff P (V.ev t i) (V.ev t j)

theorem relator_mem {A' : Free P} (d : A'.Relator L E x) : V.mem x P.X := by
  obtain ⟨_,_,_,_,_,_,_,i,j,h,rfl⟩ := d
  exact diff_mem P (ev_mem h.1 i) (ev_mem h.1 j)

theorem relators (L E : V.obj) : ∃ U, ∀ x, V.mem x U ↔ A'.Relator L E x := by
  have d : DP (singleC V) (A'.Relator L E) := by
    unfold Relator datum Equations.Valid Equations.Cmd Equations.Reads Equations.Step
    repeat first | apply DP.mem | apply DP.eq | apply DP.graph | apply DP.both | apply DP.either
                 | apply DP.imp | apply DP.some | apply DP.every | apply DF.here
                 | apply DF.const | apply DF.ordered | apply DF.ev | apply diffDF
                 | apply cmdDF A'.rows.df
                 | exact DF.here1 | exact DF.here2 | exact DF.here3 | exact DF.here4
                 | exact DF.here6.up | exact DF.here5 | exact DF.input5
  obtain ⟨U,h⟩ := V.defineSet P.X _ d
  exact ⟨U,fun x => (h _).trans ⟨fun p => p.2,fun p => ⟨relator_mem p,p⟩⟩⟩

variable {A'}

theorem Subst.command (u : Alphabet V.toSets s.base L) (d : TripleFree Q γ)
    (h : ∀ i, V.mem i V.omega → V.mem (α i) Q.X)
    (c : A'.Subst Q γ α r) (k : V.mem l L) (a : V.mem x P.X) (b : V.mem y P.X) :
    V.ev r (Quadratic.command P A'.mul l x y) = Quadratic.command Q γ l (V.ev r x) (V.ev r y) := by
  rcases (u _).mp k with rfl|rfl|rfl|⟨z,m,rfl⟩
  · rw [cmd0,cmd0,c.operates d h a b]
  · rw [cmd1,cmd1,c.lin.add a b]
  · rw [cmd2,cmd2,c.lin.smul (minus_mem s) a]
  rw [cmd_s,cmd_s,c.lin.smul m a]
end Free

end Quadratic
end Interval
end IU1636.Relative

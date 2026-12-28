import LabelledLie1636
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
namespace Labelled
open Quadratic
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
variable {R' : Free P}
variable {lie : Bool} {G': Space s}
variable {D' : Layout Q (Tags V) V.omegaTwo}

theorem cmd_map (a : Alphabet V.toSets s.base L) (d : Linear P Q α)
    (m : ∀ ⦃x y⦄, V.mem x P.X → V.mem y P.X → α (γ x y) = δ (α x) (α y))
    (h : V.mem l L) (p : V.mem x P.X) (q : V.mem y P.X) :
    α (command P γ l x y) = command Q δ l (α x) (α y) := by
  rcases (a _).mp h with rfl|rfl|rfl|⟨i,k,rfl⟩
  · rw [cmd0,cmd0,m p q]
  · rw [cmd1,cmd1,d.add p q]
  · rw [cmd2,cmd2,d.smul (minus_mem s) p]
  rw [cmd_s,cmd_s,d.smul k p]

theorem embeds_of (a : Natural s L E X o (act V H)) (b : Chart V.toSets L X H)
    (u : DisplaysOps V L Q.X M (command Q δ)) (k : Contains a.space Q (act V H V.empty) δ) :
    Embeds V.toSets L X o H Q.X Q.O M := by
  obtain ⟨r,m,j,d,p⟩ := k
  refine ⟨r,m,j,(ev_map m a.mem).symm.trans d.zero,?_⟩
  intro l x y h c t
  rw [←ev_map m (run_closed b _ h c t),←ev_map m c,←ev_map m t,(displays b).atSlot h c t,
    u.atSlot h (d.into c) (d.into t),a.same _ h _ _ c t]
  exact cmd_map a.alphabet d p h c t

def OneAssoc (V : Sets.{0}) (K A B e L E : V.obj) :=
  ∃ Y b H M, Fits V K A B e L E Y b H M ∧ V.AtMost Y V.omegaTwo ∧
    ∀ X o J N, Fits V K A B e L E X o J N → V.AtMost X V.omegaTwo → Embeds V L X o J Y b H

def OneLie (V : Sets.{0}) (K A B e L E : V.obj) :=
  ∃ Y P b I M H, Derivation.Model V K A B e L E Y P b I M H ∧ V.AtMost Y V.omegaTwo ∧
    ∀ X J o R N W, Derivation.Model V K A B e L E X J o R N W →
      V.AtMost X V.omegaTwo → Embeds V L X o W Y b H

theorem one_assoc (w : Adec V) (h : V.Next V.omegaTwo T) (s : Scalars V)
    (b : V.AtMost s.base V.omegaTwo) (a : Alphabet V.toSets s.base L)
    (n : ¬FailsTriple V.toSets s.base s.A s.B s.e L E) : OneAssoc V.toSets s.base s.A s.B s.e L E := by
  obtain ⟨Q,γ,t,d,k⟩ := universal w h s b a E false
  obtain ⟨H,M,u,p,_⟩ := presentation a d
  refine ⟨Q.X,Q.O,H,M,p,t,?_⟩
  intro X o J N g y
  have r := assoc_guest s a n g
  exact embeds_of r g.1 u (k _ _ y (r.legal (fun e => Bool.noConfusion e)))

theorem one_lie (w : Adec V) (h : V.Next V.omegaTwo T) (s : Scalars V)
    (b : V.AtMost s.base V.omegaTwo) (a : Alphabet V.toSets s.base L)
    (n : ¬Alternation.LieCase.Failure V.toSets s.base s.A s.B s.e L E) :
    OneLie V.toSets s.base s.A s.B s.e L E := by
  obtain ⟨Q,γ,t,d,k⟩ := universal w h s b a E true
  obtain ⟨P,I,M,H,p,u⟩ := lie_present a d
  refine ⟨Q.X,P,Q.O,I,M,H,p,t,?_⟩
  intro X J o R N W g y
  obtain ⟨r,m⟩ := lie_guest s a n g
  exact embeds_of r g.2.1 u (k _ _ y (r.legal (fun _ => m)))

end Labelled
end Interval
end IU1636.Relative

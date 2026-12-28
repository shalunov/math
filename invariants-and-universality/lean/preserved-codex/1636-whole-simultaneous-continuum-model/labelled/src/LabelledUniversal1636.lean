import LabelledSingleton1636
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

theorem universal (w : Adec V) (h : V.Next V.omegaTwo T) (s : Scalars V)
    (b : V.AtMost s.base V.omegaTwo) (u : Alphabet V.toSets s.base L)
    (E : V.obj) (lie : Bool) : ∃ Q : Space s, ∃ η, Universal Q L E lie η := by
  obtain ⟨P,_,⟨R⟩⟩ := free s b
  obtain ⟨U,z⟩ := R.relators L E
  by_cases a : R.Clear U
  · obtain ⟨_,B,F,c,p⟩ := w
    obtain ⟨Q,t,⟨D⟩⟩ := layout s b (tags_low V) (V.refl_bound V.omegaTwo)
    obtain ⟨M,d⟩ := decoder c p t
    obtain ⟨r,q⟩ := retraction D
    obtain ⟨η,j,l⟩ := host q u z a lie d.df
    refine ⟨Q,η,t,l,?_⟩
    intro G' γ e g
    obtain ⟨C,m,k,f⟩ := radical g.toTripleFree
    obtain ⟨J,H,v⟩ := align h e m
    obtain ⟨_,_,r',_,x⟩ := reading h d q g.toTripleFree v f
    exact ⟨r',x.forward,x.toFrame.inj,x.go,x.operate u z g v k j⟩
  exact null_host u z a lie

theorem same_quotient (h : Syntax.Con Syntax.ordinary) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧
      (((((Core M.toSets ∧ BorelHosts.BinaryFace M.toSets) ∧ Language.Negative M.toSets) ∧
        Expansion.NegativeAssoc M.toSets) ∧ Nil.Positive M.toSets) ∧
        Alternation.GroupCase.Negative M.toSets ∧ Alternation.LieCase.Negative M.toSets) ∧
      ∀ s : Scalars M, M.AtMost s.base M.omegaTwo → ∀ L, Alphabet M.toSets s.base L →
        ∀ E lie, ∃ Q : Space s, ∃ η, Universal Q L E lie η := by
  obtain ⟨M,n,T,D,t,a,y,g,l⟩ := (named_stages h).quotient
  refine ⟨M,n,⟨⟨⟨⟨⟨⟨⟨T,t⟩,tables a,ladders l,y⟩,BorelHosts.binary_face y⟩,Language.negative g t⟩,
    Expansion.negative g t⟩,Nil.positive a⟩,Alternation.GroupCase.negative g t,
    Alternation.LieCase.negative g t⟩,?_⟩
  exact fun s b _ u => universal a t.1 s b u

end Labelled
end Interval
end IU1636.Relative

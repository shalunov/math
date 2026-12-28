import SummandsImages1636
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
namespace Summands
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
variable {x' y' : Point G} {z' : Point H} {A' : Alphabet V} {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}

open IU1634.Syntax

def Hosts (V : Sets.{0}) :=
  ∃ X M o I K D T p J L w, Discrete.StandardAbelian V X M o I K ∧
    Discrete.StandardAbelian V D T p J L ∧ Discrete.Accepts V D T ∧
    Table V X D K L w ∧ Linear V X M X M D T w ∧ All V X M D T w ∧ General V X M D T w

theorem hosts (d : Displays V) : Hosts V.toSets := by
  obtain ⟨D,P,a,_,l,u⟩ := Palette.divisible_output V
  obtain ⟨G,Q,w,g,m,h,e⟩ := host d a l
  obtain ⟨s⟩ := realize m
  obtain ⟨r⟩ := realize l
  obtain ⟨f,t,b,c⟩ := transport s r w h e
  have p := realize_output r u
  exact ⟨_,_,_,_,_,_,_,_,_,_,f,s.abelian g,r.abelian a,p,t,b,c,general p c⟩

set_option maxHeartbeats 120000000
set_option maxRecDepth 24000

def code : Code (fun V _ => Hosts V) := by
  unfold Hosts Discrete.Accepts General All Linear Into Killed Discrete.AbelianOn
    Discrete.StandardAbelian Conjugation.GroupOn Language.Hom Language.Table Table
    Standard Discrete.Unary Discrete.PairOp Bits Discrete.Test Discrete.Sigma id
    Sets.productAt Sets.Product Sets.succ Sets.AtMost Sets.InjOn Sets.Map Sets.atPair
    Sets.ordered Sets.singleton
  quote1634

def Combined (V : Sets.{0}) := Charts.Combined V ∧ Hosts V

def sentence : Code (fun V _ => Combined V) := Charts.sentence.both code

theorem realized (w : NamedStages) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Combined M.toSets := by
  obtain ⟨M,n,a⟩ := Charts.realized w
  exact ⟨M,n,a,hosts (Charts.core a.1).2.2.2⟩

theorem con_bounded_tensors (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence sentence.test) := by
  obtain ⟨M,_,a⟩ := realized (named_stages h)
  exact (Syntax.con_sentence sentence).mpr ⟨M,a⟩

end Summands
end Interval
end IU1636.Relative

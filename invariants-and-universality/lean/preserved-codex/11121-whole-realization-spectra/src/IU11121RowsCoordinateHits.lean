import IU11121RowsTruthNeighborhood
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {P : Presentation O} {G₀ : Set V.obj}

variable {κ : Measured.Kind} {φ : Formula}
open IU11121.InternalTree
variable {c₀ e₀ a₀ b₀ c₁ e₁ a₁ b₁ h₀ h₁ B₀ B₁ : V.obj}
variable {ψ : Formula}

variable {st : V.obj → Forcing.Stage V.toSets}
variable {D₀ : MeasuredIteration V Z J}

theorem coordinate_hits [Countable V.obj] (gen : Generic D₀.order G₀) (mi : V.mem i J)
    (g : Generic (D₀.stages i).forcing (PrefixFilter D₀ G₀ i))
    (A : g.Domain) (nonempty : ∃ x, g.mem x (g.name (D₀.stages i).carrier))
    (dense : ∀ x, g.mem x (g.name (D₀.stages i).carrier) →
      ∃ y, g.mem y A ∧ g.mem y (g.name (D₀.stages i).carrier) ∧
        HasEdge g.mem (g.name (D₀.stages i).relation) y x) :
    ∃ p ∈ G₀, Dom V.toSets p i ∧ g.mem (g.name (V.app p i)) A := by
  obtain ⟨a,rfl⟩ := as_name g A
  obtain ⟨P,_⟩ := D₀.read i mi
  obtain ⟨X,hX⟩ := V.cut D₀.presentation.carrier (push i (push P.edges (V.env a)))
    (fun z => ∃ v x, Forcing.Prefix V.toSets (z 0) (z 1) v ∧ V.atPair (z 0) (z 1) x ∧
      stageAccept V (z 2) v x (z 3)) (by
        apply D.some
        apply D.some
        exact (prefixD V 2 3 1).both ((D.atPair V 2 3 0).both (dAccept V 4 1 0 5)))
  obtain ⟨p,pg,dec⟩ := gen.ground X
  have hp := gen.valid _ pg
  have sp : Supported V J p := hp.1.1
  rcases dec with m|miss
  · obtain ⟨_,v,x,pv,at',ac⟩ := (hX _).mp m
    have h : V.atPair p i x := at'
    refine ⟨p,pg,⟨_,h⟩,?_⟩
    rw [sp.eval h]
    exact (accepts_iff P (valid_prefix hp.1 mi pv).1).mp ac _ g (prefix_in gen mi pg pv)
  obtain ⟨u,pr⟩ := prefix_exists V p i
  have ug := prefix_in gen mi pg pr
  obtain ⟨z,mc,le⟩ : ∃ z, g.mem z (g.name (D₀.stages i).carrier) ∧
      (Dom V.toSets p i → z = g.name (V.app p i)) := by
    by_cases h : Dom V.toSets p i
    · exact ⟨_,(valid_prefix hp.1 mi pr).2 h _ g ug,fun _ => rfl⟩
    obtain ⟨w,mw⟩ := nonempty
    exact ⟨w,mw,fun m => (h m).elim⟩
  obtain ⟨y,test,ok,edge⟩ := dense z mc
  obtain ⟨b,rfl⟩ := as_name g y
  obtain ⟨s,ref,dom,v,pv,ev⟩ := realize_stage_value mi hp pr g ug ok
    (fun m => (le m) ▸ edge) test
  have ss : Supported V J s := ref.1.1.1
  have ac := (accepts_iff P (valid_prefix ref.1.1 mi pv).1).mpr ev
  exact (miss s ref ((hX s).mpr ⟨(D₀.presentation.valid _).mpr ref.1,
    v,_,pv,ss.at dom,ac⟩)).elim

def CoordinateFilter (d : MeasuredIteration V Z J) (G : Set V.obj) (i : V.obj)
    (g : Generic (d.stages i).forcing (PrefixFilter d G i)) : Set g.Domain :=
  {x | ∃ p ∈ G, Dom V.toSets p i ∧
    HasEdge g.mem (g.name (d.stages i).relation) (g.name (V.app p i)) x}

theorem coordinate_value (gen : Generic D₀.order G₀) (mi : V.mem i J)
    (g : Generic (D₀.stages i).forcing (PrefixFilter D₀ G₀ i))
    (pg : p ∈ G₀) (dom : Dom V.toSets p i) :
    g.mem (g.name (V.app p i)) (g.name (D₀.stages i).carrier) := by
  obtain ⟨u,pre⟩ := prefix_exists V p i
  exact (valid_prefix (gen.valid _ pg).1 mi pre).2 dom _ g (prefix_in gen mi pg pre)

theorem coordinate_refines (gen : Generic D₀.order G₀) (mi : V.mem i J)
    (g : Generic (D₀.stages i).forcing (PrefixFilter D₀ G₀ i))
    (sg : s ∈ G₀) (ref : Forcing.Refines D₀.order s p) (dom : Dom V.toSets p i) :
    HasEdge g.mem (g.name (D₀.stages i).relation) (g.name (V.app s i)) (g.name (V.app p i)) := by
  obtain ⟨u,pu⟩ := prefix_exists V s i
  obtain ⟨v,pv⟩ := prefix_exists V p i
  exact (ref.2.2.2 i mi u v pu pv).2 dom _ g (prefix_in gen mi sg pu)

end
end IU11121.Spectra.FreshRows

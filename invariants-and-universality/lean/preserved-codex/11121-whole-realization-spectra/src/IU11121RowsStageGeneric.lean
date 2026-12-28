import IU11121RowsCoordinateGeneric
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

theorem coordinate_data [Countable V.obj] (d : MeasuredIteration V Z J) (mi : V.mem i J) :
    ∃ P : Presentation (V:=V) (d.stages i).forcing,
      ∀ G (g : Generic (d.stages i).forcing G), IterandData (extension P g)
        (Forcing.kind V.toSets Z i) (g.name (d.stages i).carrier) (g.name (d.stages i).relation) := by
  obtain ⟨P,read⟩ := d.read i mi
  obtain ⟨H,B,c,e,a,b,m⟩ := d.run.records i mi
  obtain ⟨hc,he,ha,hb⟩ := read _ _ _ _ _ _ m
  subst c e a b
  obtain ⟨r,pre⟩ := prefix_exists V d.history i
  have names := (d.run.read mi pre m).2.2.2.2
  refine ⟨P,?_⟩
  unfold Forcing.kind
  split
  · next h => exact (order_iff P d.random).mp (names.1 h)
  · next h => exact (order_iff P d.star).mp (names.2 h)

def TreeCoordinate (d : MeasuredIteration V Z J) (G : Set V.obj) (i : V.obj) :=
  ∃ (P : Presentation (V:=V) (d.stages i).forcing)
    (g : Generic (d.stages i).forcing (PrefixFilter d G i)),
    let W := extension P g
    let k := Forcing.kind V.toSets Z i
    ∃ Φ N : W.obj, Scale W.toSets Φ N ∧
      (∀ x, g.mem x (g.name (d.stages i).carrier) ↔ InternalTree.Condition W.toSets k Φ N x) ∧
      (∀ x y, HasEdge g.mem (g.name (d.stages i).relation) x y ↔
        Forcing.Refines (InternalTree.order W.toSets k Φ N) x y) ∧
      Generic (InternalTree.order W.toSets k Φ N) (CoordinateFilter d G i g)

theorem stage_generic [Countable V.obj] (gen : Generic D₀.order G₀) (mi : V.mem i J) :
    TreeCoordinate D₀ G₀ i := by
  obtain ⟨P,data⟩ := coordinate_data D₀ mi
  let g := prefix_generic gen mi
  let W := extension P g
  let k := Forcing.kind V.toSets Z i
  obtain ⟨Φ,N,sc,mem,ed⟩ := data _ g
  let Q := InternalTree.order W.toSets k Φ N
  have rel (x y) : HasEdge g.mem (g.name (D₀.stages i).relation) x y ↔ Forcing.Refines Q x y :=
    (edge_equiv W _ _ _).trans (ed x y)
  obtain ⟨p,hp,_⟩ := full_condition (normalized P g) k sc
  exact ⟨P,g,Φ,N,sc,mem,rel,coordinate_generic gen mi g P (Q:=Q) mem rel ⟨p,hp⟩⟩

theorem split_coordinate_generics (h : ConZFC) :
    ∃ V : ZFCModel.{0}, Countable V.obj ∧ V.GCH ∧ ∃ Z, Forcing.Split V.toSets Z ∧
      ∃ d : MeasuredIteration V Z V.omegaTwo, ∃ G, V.empty ∈ G ∧
        ∃ g : Generic d.order G, Countable (extension d.presentation g).obj ∧
          StandardApp (extension d.presentation g) ∧
          (∀ i, V.mem i V.omegaTwo → TreeCoordinate d G i) ∧
          ∀ s φ, Formula.holds (extension d.presentation g).mem (g.name ∘ s) φ ↔
            Forcing.Seen G (Forcing.Forces d.order s φ) := by
  obtain ⟨V,ct,gch,Z,split,d,G,m,g,c,n,_,t⟩ := split_iteration h
  exact ⟨V,ct,gch,Z,split,d,G,m,g,c,n,fun _ mi => stage_generic g mi,t⟩

end
end IU11121.Spectra.FreshRows

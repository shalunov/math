import IU11121RowsColumnCover
import IU11121RowsChooseMove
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
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

theorem small_column (d : MeasuredIteration V Z J) (mi : V.mem i J)
    (P : Presentation (d.stages i).forcing) (valid : ∀ w, V.mem w D → d.order.valid w)
    (col : ProjectedColumn V D i T) (g : Generic (d.stages i).forcing G₀)
    {Φ N q : g.Domain} (rd : TreeReads (extension P g) κ Φ N q (g.name T)) :
    ∃ B U, V.sub B D ∧ FiniteSet V B ∧ ProjectedColumn V B i U ∧
      TreeReads (extension P g) κ Φ N q (g.name U) := by
  obtain ⟨S,r,tr,l,L,ml,sub,fin,read⟩ := rd
  obtain ⟨B,sb,fb,all⟩ := cover_column d mi P valid col g fin sub
  obtain ⟨U,hu⟩ := projected_column d mi P (fun _ m => valid _ (sb _ m))
  exact ⟨B,U,sb,fb,hu,S,r,tr,l,L,ml,fun y h => (hu.read g y).mpr (all _ h),fin,read⟩

theorem TreeReads.increase (h : TreeReads V κ Φ N q D) (sub : V.sub D E) :
    TreeReads V κ Φ N q E := by
  obtain ⟨S,r,tr,l,B,ml,sb,rest⟩ := h
  exact ⟨S,r,tr,l,B,ml,fun _ m => sub _ (sb _ m),rest⟩

theorem ProjectedColumn.mono (a : ProjectedColumn V A i S) (b : ProjectedColumn V B i T)
    (g : Generic O G₀) (sub : V.sub A B) :
    ∀ y, g.mem y (g.name S) → g.mem y (g.name T) := by
  intro y h
  obtain ⟨w,v,x,m,p,vg,k,rfl⟩ := (a.read g _).mp h
  exact (b.read g _).mpr ⟨w,v,x,sub _ m,p,vg,k,rfl⟩

theorem TreeReads.covers (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (h : TreeReads V κ Φ N q D)
    (cp : InternalTree.Condition V.toSets κ Φ N p) (pq : InternalTree.Refines V.toSets p q) :
    ∃ w u, V.mem w D ∧ InternalTree.Condition V.toSets κ Φ N w ∧
      InternalTree.Condition V.toSets κ Φ N u ∧
      InternalTree.Refines V.toSets u p ∧ InternalTree.Refines V.toSets u w := by
  obtain ⟨T,r,tr,read⟩ := h
  obtain ⟨B,sb,_,all⟩ := read_predense std sc tr read
  obtain ⟨w,u,m,g⟩ := all p cp pq
  exact ⟨w,u,sb _ m,g⟩

end
end IU11121.Spectra.FreshRows

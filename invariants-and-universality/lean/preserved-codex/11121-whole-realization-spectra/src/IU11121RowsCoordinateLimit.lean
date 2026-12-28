import IU11121RowsAlignedNames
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

theorem coordinate_limit (run : IterationRun D₀ book f)
    (rangeF : ∀ p, V.mem p F ↔ ∃ n : Iℕ V, p = V.app f n.val)
    (mi : V.mem i J) (present : ∃ p, V.mem p F ∧ Dom V.toSets p i)
    (g₀ : Generic (D₀.stages i).forcing G₀) (all : HasPrefixes V F i G₀) :
    ∃ x, CommonAt D₀ F i g₀ x := by
  obtain ⟨⟨X,mf⟩,valid,desc,active⟩ := run
  obtain ⟨p,mp,dp⟩ := present
  obtain ⟨k,rfl⟩ := (rangeF _).mp mp
  obtain ⟨α,start,step⟩ := active i mi ⟨k,dp⟩
  obtain ⟨x,y,m⟩ := book.complete i mi
  let P := book.table.code i mi
  let W := extension P g₀
  let kind := Forcing.kind V.toSets Z i
  let Q := InternalTree.order W.toSets kind (g₀.name x) (g₀.name y)
  have sp (n : Iℕ V) : Supported V J (V.app f n.val) := (valid n).1.1
  obtain ⟨h,mh,ev⟩ := delayed_sequence mf α start
    (fun n => (valid n).2 i) sp
  have mem (n : Iℕ V) : V.mem (V.app f n.val) F := (rangeF _).mpr ⟨n,rfl⟩
  obtain ⟨sc,car,ed⟩ := book.correct i mi x y m _ g₀
  have rel (a b) : HasEdge g₀.mem (g₀.name (D₀.stages i).relation) a b ↔
      Forcing.Refines Q a b := (edge_equiv W _ _ _).trans (ed _ _)
  obtain ⟨q,cq,lower⟩ := aligned_names P g₀ (κ:=kind)
    (car:=g₀.name (D₀.stages i).carrier) sc mh (by
      intro a b ab
      obtain ⟨u,pu⟩ := prefix_exists V (V.app f (α+b).val) i
      rw [ev a,ev b]
      exact step x y m a b ab u pu _ g₀ (all _ (mem _) _ pu))
  refine ⟨q,(car _).mpr cq,?_⟩
  intro s w ms sw
  obtain ⟨a,rfl⟩ := (rangeF _).mp ms
  have back := desc a (α+a) (le_add_of_nonneg_left (ProductSpace.N.nonneg _))
  obtain ⟨u,pu⟩ := prefix_exists V (V.app f (α+a).val) i
  obtain ⟨v,pv⟩ := prefix_exists V (V.app f a.val) i
  have edge := (back.2.2.2 i mi u v pu pv).2 ⟨w,sw⟩ _ g₀ (all _ (mem _) _ pu)
  rw [← (sp a).eval sw]
  have gd := (lower a).1
  rw [ev a] at gd
  have le := (rel _ _).mp edge
  exact (rel _ _).mpr (Forcing.Refines.trans (show Forcing.Refines Q q _ from
    ⟨cq,le.1,gd⟩) le)

end
end IU11121.Spectra.FreshRows

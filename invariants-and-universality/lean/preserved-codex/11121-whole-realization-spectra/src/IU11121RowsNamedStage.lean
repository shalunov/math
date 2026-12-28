import IU11121RowsNamedOrder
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

theorem named_stage [Countable V.obj] (P : Presentation O) (code : IterandFormula κ φ)
    (h : NamesOrder V φ P.carrier P.edges a b) :
    ∃ s : Forcing.Stage V.toSets, s.forcing = O ∧ s.carrier = a ∧ s.relation = b ∧
      StageMeaning V.toSets s κ := by
  have test (G) (g : Generic O G) : ∃ Φ N, Scale (extension P g).toSets Φ N ∧
      (∀ x, g.mem x (g.name a) ↔ InternalTree.Condition (extension P g).toSets κ Φ N x) ∧
      (∀ x y, HasEdge g.mem (g.name b) x y ↔
        Forcing.Refines (InternalTree.order (extension P g).toSets κ Φ N) x y) := by
    obtain ⟨Φ,N,sc,mem,ed⟩ := (order_iff P code).mp h G g
    exact ⟨Φ,N,sc,mem,fun x y => (edge_equiv (extension P g) _ _ _).trans (ed x y)⟩
  let s : Forcing.Stage V.toSets := {
    forcing := O
    carrier := a
    relation := b
    reflexive := by
      intro G g x m
      obtain ⟨Φ,N,_,mem,ed⟩ := test G g
      exact (ed x x).mpr (Forcing.self ((mem _).mp m))
    transitive := by
      intro G g x y z u v
      obtain ⟨Φ,N,_,_,ed⟩ := test G g
      exact (ed x z).mpr (((ed x y).mp u).trans ((ed y z).mp v)) }
  refine ⟨s,rfl,rfl,rfl,?_⟩
  intro G g
  obtain ⟨Φ,N,sc,mem,ed⟩ := test G g
  exact ⟨extension P g,Equiv.refl g.Domain,Φ,N,fun _ _ => Iff.rfl,sc,mem,ed⟩

theorem next_measured_stage [Countable V.obj] (P : Presentation O) (κ : Measured.Kind) :
    ∃ s : Forcing.Stage V.toSets, s.forcing = O ∧ StageMeaning V.toSets s κ := by
  obtain ⟨φ,code⟩ := uniform_iterand κ
  obtain ⟨a,b,h⟩ := name_order P (κ:=κ) code
  obtain ⟨s,eq,_,_,sem⟩ := named_stage P (κ:=κ) code h
  exact ⟨s,eq,sem⟩

theorem after_segment [Countable V.obj] {st : V.obj → Forcing.Stage V.toSets}
    (tab : StageTable V st J C E A B) (κ : Measured.Kind) :
    ∃ K, (∀ i, V.mem i J → ∀ a, ∃ n, V.mem n K ∧
      ∀ G (g : Generic (st i).forcing G),
        g.mem (g.name a) (g.name (st i).carrier) → g.name n = g.name a) ∧
      ∃ s : Forcing.Stage V.toSets, s.forcing = smallSegment V st J K ∧
        StageMeaning V.toSets s κ := by
  obtain ⟨K,hK⟩ := table_name_set tab
  obtain ⟨U⟩ := present_segment tab K
  exact ⟨K,hK,next_measured_stage U κ⟩

end
end IU11121.Spectra.FreshRows

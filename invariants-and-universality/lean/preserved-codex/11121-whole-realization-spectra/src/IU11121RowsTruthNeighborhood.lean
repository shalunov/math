import IU11121RowsInstallValue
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

theorem member_nearby (g : Generic O G₀) (m : g.mem (g.name x) (g.name y)) :
    ∃ r ∈ G₀, ∀ G (l : Generic O G), r ∈ G → l.mem (l.name x) (l.name y) := by
  obtain ⟨r,rg,h⟩ := (g.truth (push x (V.env y)) (.mem 0 1)).mp m
  exact ⟨r,rg,fun _ l rl => (l.truth (push x (V.env y)) (.mem 0 1)).mpr ⟨r,rl,h⟩⟩

theorem edge_nearby (P : Presentation O) (g : Generic O G₀)
    (m : HasEdge g.mem (g.name e) (g.name x) (g.name y)) :
    ∃ r ∈ G₀, ∀ G (l : Generic O G), r ∈ G →
      HasEdge l.mem (l.name e) (l.name x) (l.name y) := by
  let s := push x (push y (V.env e))
  let θ := Forcing.Syntax.entry 2 0 1
  have read (G) (l : Generic O G) : θ.holds l.mem (l.name ∘ s) ↔
      HasEdge l.mem (l.name e) (l.name x) (l.name y) :=
    (Forcing.Syntax.holds_entry (extension P l).toSets _ (extension P l).laws _ _ _).trans
      (edge_equiv (extension P l) _ _ _).symm
  obtain ⟨r,rg,h⟩ := (g.truth s θ).mp ((read _ g).mpr m)
  exact ⟨r,rg,fun G l rl => (read G l).mp ((l.truth s θ).mpr ⟨r,rl,h⟩)⟩

theorem realize_stage_value [Countable V.obj] (mi : V.mem i J) (hp : D₀.order.valid p)
    (pr : Forcing.Prefix V.toSets p i u) (g : Generic (D₀.stages i).forcing G₀) (ug : u ∈ G₀)
    (valid : g.mem (g.name x) (g.name (D₀.stages i).carrier))
    (le : Dom V.toSets p i →
      HasEdge g.mem (g.name (D₀.stages i).relation) (g.name x) (g.name (V.app p i)))
    (test : g.mem (g.name x) (g.name A)) :
    ∃ s, Forcing.Refines D₀.order s p ∧ Dom V.toSets s i ∧
      ∃ v, Forcing.Prefix V.toSets s i v ∧
        ∀ G (l : Generic (D₀.stages i).forcing G), v ∈ G →
          l.mem (l.name (V.app s i)) (l.name A) := by
  obtain ⟨P,_⟩ := D₀.read i mi
  obtain ⟨a,ag,v⟩ := member_nearby g valid
  obtain ⟨b,bg,t⟩ := member_nearby g test
  obtain ⟨c,cg,ca,cb⟩ := g.directed _ ag _ bg
  obtain ⟨d,dg,dc,du⟩ := g.directed _ cg _ ug
  have ex : ∃ r, Forcing.Refines (D₀.stages i).forcing r d ∧
      (Dom V.toSets p i → ∀ G (l : Generic (D₀.stages i).forcing G), r ∈ G →
        HasEdge l.mem (l.name (D₀.stages i).relation) (l.name x) (l.name (V.app p i))) := by
    by_cases m : Dom V.toSets p i
    · obtain ⟨e,eg,w⟩ := edge_nearby P g (le m)
      obtain ⟨r,_,rd,re⟩ := g.directed _ dg _ eg
      exact ⟨r,rd,fun _ G l h => w G l (l.weaker _ h _ re)⟩
    exact ⟨d,self (g.valid _ dg),fun z => (m z).elim⟩
  obtain ⟨r,rd,w⟩ := ex
  obtain ⟨s,sp,ds,ps,ev⟩ := lift_and_set hp mi pr (rd.trans du)
    (x:=x) (fun G l h => v G l (l.weaker _ h _ ((rd.trans dc).trans ca))) w
  refine ⟨s,sp,ds,r,ps,?_⟩
  intro G l h
  rw [ev G l h]
  exact t G l (l.weaker _ h _ ((rd.trans dc).trans cb))

end
end IU11121.Spectra.FreshRows

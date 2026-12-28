import ArityLocal1636

/-! Locality for operations and predicates of the interpreted universe. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A]
  {F X Y Z : ∀ U : Ultra A, Obj U}

namespace SectionName
theorem raw (x : Name A) : SectionName (fun U => obj U x) := ⟨x,fun _ => rfl⟩
theorem nat : SectionName (naturals (A := A)) := raw (omegaName A)
theorem re : SectionName (reals (A := A)) := ⟨powerName (omegaName A),fun U => power_obj U _⟩
theorem om : SectionName (omega (A := A)) := raw (listName vn)
theorem bottom : SectionName (null (A := A)) := raw empty
theorem ordered (x : SectionName X) (y : SectionName Y) :
    SectionName (fun U => opair (X U) (Y U)) := by
  obtain ⟨a,ha⟩ := x;obtain ⟨b,hb⟩ := y
  exact ⟨pair a b,fun U => by dsimp only;rw [ha,hb,opair_at]⟩
theorem insert (x : SectionName X) (y : SectionName Y) :
    SectionName (fun U => adj (X U) (Y U)) := by
  obtain ⟨a,ha⟩ := x;obtain ⟨b,hb⟩ := y
  exact ⟨insertTop a b,fun U => by dsimp only;rw [ha,hb,adj_at]⟩
theorem cart (x : SectionName X) (y : SectionName Y) :
    SectionName (fun U => product (X U) (Y U)) := by
  obtain ⟨a,ha⟩ := x;obtain ⟨b,hb⟩ := y
  exact ⟨prodName a b,fun U => by dsimp only;rw [ha,hb,prod_obj]⟩
theorem subsets (x : SectionName X) : SectionName (fun U => power (X U)) := by
  obtain ⟨a,ha⟩ := x
  exact ⟨powerName a,fun U => by dsimp only;rw [ha,power_obj]⟩
theorem belongs (x : SectionName X) (y : SectionName Y) :
    Local (fun U => X U ∈ Y U) := by
  obtain ⟨a,ha⟩ := x;obtain ⟨b,hb⟩ := y
  exact ⟨mem a b,fun U => by dsimp only;rw [ha,hb,mem_obj]⟩
theorem equal (x : SectionName X) (y : SectionName Y) :
    Local (fun U => X U = Y U) := by
  obtain ⟨a,ha⟩ := x;obtain ⟨b,hb⟩ := y
  exact ⟨beq a b,fun U => by dsimp only;rw [ha,hb,eq_obj]⟩

theorem edge (f : SectionName F) (x : SectionName X) (y : SectionName Y) :
    Local (fun U => Edge (F U) (X U) (Y U)) := (x.ordered y).belongs f

theorem contained (x : SectionName X) (y : SectionName Y) :
    Local (fun U => Sub (X U) (Y U)) := by
  unfold Sub
  exact Local.all fun z => ((raw z).belongs x).imp ((raw z).belongs y)

theorem arrow (f : SectionName F) (x : SectionName X) (y : SectionName Y) :
    Local (fun U => Arr (F U) (X U) (Y U)) := by
  simp only [arr_iff,Single]
  refine (f.contained (x.cart y)).and (Local.and ?_ ?_)
  · refine Local.all fun i => (((raw i).belongs x).imp (Local.all fun a =>
      ((raw a).belongs y).imp (Local.all fun b => ((raw b).belongs y).imp ?_)))
    exact ((f.edge (raw i) (raw a)).and (f.edge (raw i) (raw b))).imp ((raw a).equal (raw b))
  · exact Local.all fun i => ((raw i).belongs x).imp (Local.ex fun a =>
      ((raw a).belongs y).and (f.edge (raw i) (raw a)))

theorem arrows (f : SectionName F) (x : SectionName X) (y : SectionName Y) :
    Local (fun U => FunctionSet (F U) (X U) (Y U)) := by
  unfold FunctionSet
  exact Local.all fun g => ((raw g).belongs f).iff ((raw g).arrow x y)
end SectionName

theorem all_functions (x y : Name A) :
    ∃ S : Name A, ∀ V, FunctionSet (obj V S) (obj V x) (obj V y) := by
  obtain ⟨S,h⟩ := Local.select (S := fun V s => FunctionSet s (obj V x) (obj V y))
    fun s => (SectionName.raw s).arrows (.raw x) (.raw y)
  exact ⟨S,fun V => h V (function_set V ..)⟩
end IU.Model1636.Extension

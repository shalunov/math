import CostPower1636

/-! Encode the graphs of two binary operations by one subset of the
fourth power of the reals. The tags are distinct internal reals. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    {X Y F G J K R : Obj U}

def Binary {V : Ultra A} (X F : Obj V) := Arr F (product X X) X
def App {V : Ultra A} (F x y z : Obj V) := Edge F (opair x y) z

def Mark {V : Ultra A} (J F b q : Obj V) :=
  ∃ x y z, App F x y z ∧ ∃ i j k, Edge J x i ∧ Edge J y j ∧ Edge J z k ∧
    q = opair (opair b i) (opair j k)

def Record {V : Ultra A} (J F G R : Obj V) :=
  Cut (Quad (reals V)) R fun q => Mark J F (null V) q ∨ Mark J G (naturals V) q

namespace SectionName
variable {X F G J B R : ∀ V : Ultra A, Obj V}

theorem binary (x : SectionName X) (f : SectionName F) :
    Local (fun V => Binary (X V) (F V)) := f.arrow (x.cart x) x

theorem app (f : SectionName F) (x : SectionName X) (y : SectionName G) (z : SectionName B) :
    Local (fun V => App (F V) (X V) (G V) (B V)) := f.edge (x.ordered y) z

theorem mark (j : SectionName J) (f : SectionName F) (b : SectionName B) (q : SectionName R) :
    Local (fun V => Mark (J V) (F V) (B V) (R V)) := by
  unfold Mark
  exact Local.ex fun x => Local.ex fun y => Local.ex fun z =>
    (f.app (raw x) (raw y) (raw z)).and (Local.ex fun a => Local.ex fun d => Local.ex fun c =>
      (j.edge (raw x) (raw a)).and ((j.edge (raw y) (raw d)).and
        ((j.edge (raw z) (raw c)).and (q.equal ((b.ordered (raw a)).ordered
          ((raw d).ordered (raw c)))))))

theorem quad : SectionName (fun V : Ultra A => Quad (reals V)) := (re.cart re).cart (re.cart re)
end SectionName

theorem Local.disj {P Q : Ultra A → Prop} (p : Local P) (q : Local Q) :
    Local (fun V => P V ∨ Q V) := by
  obtain ⟨x,h⟩ := p
  obtain ⟨y,k⟩ := q
  exact ⟨x ⊔ y,fun V => by dsimp only;rw [either,h,k]⟩

theorem SectionName.record {F G J R : ∀ V : Ultra A, Obj V} (j : SectionName J)
    (f : SectionName F) (g : SectionName G) (r : SectionName R) :
    Local (fun V => Record (J V) (F V) (G V) (R V)) := by
  unfold Record
  exact quad.cutting r (P := fun V q => Mark (J V) (F V) (null V) q ∨
      Mark (J V) (G V) (naturals V) q)
    (fun q => (j.mark f bottom (raw q)).disj (j.mark g nat (raw q)))

theorem record_exists (J F G : Obj U) :
    ∃ R ∈ power (Quad (reals U)), Record J F G R := by
  obtain ⟨j,rfl⟩ := onto U J
  obtain ⟨f,rfl⟩ := onto U F
  obtain ⟨g,rfl⟩ := onto U G
  obtain ⟨d,hd⟩ := onto U (Quad (reals U))
  let S (V : Ultra A) (q : Obj V) := Mark (obj V j) (obj V f) (null V) q ∨
    Mark (obj V j) (obj V g) (naturals V) q
  have localS (q : Name A) : Local (fun V => S V (obj V q)) := by
    unfold S
    open SectionName in
      exact ((raw j).mark (raw f) bottom (raw q)).disj ((raw j).mark (raw g) nat (raw q))
  obtain ⟨r,hr⟩ := Local.cut (S := S) localS d
  have rr : Record (obj U j) (obj U f) (obj U g) (obj U r) := by
    intro q
    rw [hr,hd]
  exact ⟨_,(mem_power U ..).mpr (fun q hq => ((rr q).mp hq).1),rr⟩

theorem tag_ne (U : Ultra A) : null U ≠ naturals U := by
  intro he
  apply not_null U (obj U (num 0))
  rw [he];exact U.up (num_mem 0) U.top

theorem tag_empty (U : Ultra A) : null U ∈ reals U :=
  (mem_power U ..).mpr fun q hq => (not_null U q hq).elim
theorem tag_full (U : Ultra A) : naturals U ∈ reals U :=
  (mem_power U ..).mpr fun _ h => h

theorem real_records (a : Arithmetic U) :
    Equip (card U theta) (power (Quad (reals U))) :=
  equip_trans U (records_size a) (power_transport (prod_transport (prod_transport a.2.1)))
end IU.Model1636.Extension

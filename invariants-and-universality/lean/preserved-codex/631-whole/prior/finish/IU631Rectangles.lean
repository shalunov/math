import IU631Partition
open IU823 IU631
open IU823FO (Model)
open IU631FO (Iso)
open ZFSet (pair)
open InvariantsUniversality.Chapter6
noncomputable section
namespace IU631Final
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
universe u v w
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
variable {α : Type v} {β : Type w} {A : Box Z α} {B : Box Z β}
variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ L} {n : ℕ}


open IU633FO
variable {b : Tag κ → ℕ}

def Sections (Z : TransitiveZF L) (h : κ.toZFSet ∈ L) (b : Tag κ → ℕ) :=
  ∀ A, Full (X Z h) A → ∃ S, Full (K Z h) S ∧
    ∀ a ∈ S, ∃ R, Full (Q Z) R ∧ ∀ t ∈ S, b t = b a → ∀ u ∈ R, (u,t) ∈ A

theorem common (I : Iso M Z) (ad : IU823FO.AD M) (init : InitialIn Z h)
    (size : omega < κ) (kind : (¬ CofinalOmega Z h) ∨ Intervals Z h b) :
    Sections Z h b := by
  intro A ha
  obtain ⟨S,hq⟩ := quotient_exists M
  let D := graphChart I ((quotient_iff (M:=M) _).mp hq)
  let E := Chart.direct I (K Z h) (ki Z h)
  obtain ⟨U,hu,u⟩ := (D.prod E).encode33 ha
  have k := tagOrd I h
  have o := tagBig I h size
  have c := tagCard I h init
  rcases kind with a|p
  · obtain ⟨R,B,r,l,t⟩ :=
      (printed_rectangles_6_3_3 ad hq k o c hu).2.1 (mt (fromCof I h) a)
    refine ⟨_,E.decode33 l,fun _ _ => ⟨_,D.decode33 r,?_⟩⟩
    intro v hv _ x hx
    exact (u (x,v)).mp (t _ ((cart_spec (M:=M) _ _ _).mpr ⟨_,_,rfl,hx,hv⟩))
  · obtain ⟨P,hp,pi⟩ := partition I h p
    obtain ⟨T,ht,m⟩ := any_partition ad hq k o c hu P hp
    refine ⟨_,E.decode33 ht,?_⟩
    intro a ha'
    obtain ⟨i,hi,e⟩ := pi a
    obtain ⟨R,hr,r⟩ := m i hi ⟨I.tag h a,ha',(e a).mpr rfl⟩
    refine ⟨_,D.decode33 hr,?_⟩
    intro v hv eq x hx
    exact (u (x,v)).mp (r _ _ hx hv ((e v).mpr eq))

def Positive (Z : TransitiveZF L) (h : κ.toZFSet ∈ L) (n : ℕ) :=
  (∃ w, Witness (X Z h) n (graph (X Z h)) w) ∧
  ∃ g, Witness (X Z h) n (bag (X Z h)) g

theorem sectionsPositive {J f : U} (hb : Num (K Z h) b) (d : Tag κ)
    (hj : Ternary Z J) (hf : Criterion Z h n b f)
    (sec : Sections Z h b) : Positive Z h n := by
  obtain ⟨g,w,hg,hw,hit⟩ := positiveTransfer hb d hj hf
  refine ⟨⟨w,hw,?_⟩,g,hg,?_⟩
  · intro A ha y
    obtain ⟨S,hs,r⟩ := sec _ ha
    obtain ⟨t,i,s,_,e⟩ := hit A S hs r y
    exact ⟨t,i,s,e⟩
  · intro A ha y
    obtain ⟨S,hs,r⟩ := sec _ ha
    obtain ⟨t,i,s,e,_⟩ := hit A S hs r y
    exact ⟨t,i,s,e⟩

end IU631Final

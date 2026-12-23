module
public import KunenBorelCantorCatalogExact

@[expose] public section
universe u
namespace InvariantsUniversality.KunenBorel
open scoped Classical Ordinal
open InvariantsUniversality.LevelDivision.Code
noncomputable section

def Rectangles (A : Type u) : Set (Set (A×A)) := Set.image2 Set.prod Set.univ Set.univ

def Kunen (A : Type u) : Prop :=
  ∀ S : Set (A×A), @MeasurableSet _ (MeasurableSpace.generateFrom (Rectangles A)) S

def Represent {A : Type u} (R : Set (Cantor×Cantor)) (S : Set (A×A)) : Prop :=
  ∃ p q : A → Cantor, ∀ x y, (p x,q y) ∈ R ↔ (x,y) ∈ S

def Decoder (A : Type u) (R : Set (Cantor×Cantor)) : Prop :=
  ∀ S : Set (A×A), Represent R S

theorem rect_pullback {A : Type u} {R : Set (Cantor×Cantor)} (hR : MeasurableSet R)
    {S : Set (A×A)} (hS : Represent R S) :
    @MeasurableSet _ (MeasurableSpace.generateFrom (Rectangles A)) S := by
  obtain ⟨p,q,h⟩ := hS
  let M : MeasurableSpace A := ⊤
  have e : @Prod.instMeasurableSpace A A M M = MeasurableSpace.generateFrom (Rectangles A) := by
    change @Prod.instMeasurableSpace A A ⊤ ⊤ = _
    exact (@generateFrom_prod A A ⊤ ⊤).symm
  have hp : @Measurable A Cantor M _ p := measurable_from_top
  have hq : @Measurable A Cantor M _ q := measurable_from_top
  rw [← e]
  have hh := ((hp.comp (@measurable_fst A A M M)).prodMk
    (hq.comp (@measurable_snd A A M M))) hR
  exact hh.congr (Set.ext (fun z => h z.1 z.2))

theorem each_rect_expression {A : Type u} (S : Set (A×A))
    (h : @MeasurableSet _ (MeasurableSpace.generateFrom (Rectangles A)) S) :
    ∃ R : Set (Cantor×Cantor), MeasurableSet R ∧ Represent R S := by
  induction h with
  | basic S h =>
    obtain ⟨U,_,V,_,rfl⟩ := h
    let R : Set (Cantor×Cantor) := {z | z.1 0 = true ∧ z.2 0 = true}
    have hR : MeasurableSet R :=
      (keyMeasurable (fun z : Cantor×Cantor => if z.1 0 then 1 else 0)
        ((measurable_of_countable (fun b : Bool => if b then 1 else 0)).comp
          ((measurable_pi_apply 0).comp measurable_fst)) 1).inter
        (keyMeasurable (fun z : Cantor×Cantor => if z.2 0 then 1 else 0)
          ((measurable_of_countable (fun b : Bool => if b then 1 else 0)).comp
            ((measurable_pi_apply 0).comp measurable_snd)) 1) |>.congr
              (Set.ext (fun z => by cases h : z.1 0 <;> cases k : z.2 0 <;> simp [R,h,k]))
    exact ⟨R,hR,fun x _ => decide (x∈U),fun y _ => decide (y∈V),fun x y => by simp [R]; rfl⟩
  | empty => exact ⟨∅,MeasurableSet.empty,fun _ _ => false,fun _ _ => false,fun _ _ => Iff.rfl⟩
  | compl S h ih =>
    obtain ⟨R,hR,p,q,hh⟩ := ih
    exact ⟨Rᶜ,hR.compl,p,q,fun x y => not_congr (hh x y)⟩
  | iUnion S h ih =>
    choose R hm hr using ih
    choose p q hpq using hr
    let F (n : ℕ) (z : Cantor×Cantor) := (cantorRow z.1 n,cantorRow z.2 n)
    let R' : Set (Cantor×Cantor) := ⋃ n, F n ⁻¹' R n
    have hF (n : ℕ) : Measurable (F n) :=
      ((cantorRow_measurable n).comp measurable_fst).prodMk ((cantorRow_measurable n).comp measurable_snd)
    refine ⟨R',MeasurableSet.iUnion (fun n => hF n (hm n)),fun x => cantorJoin (fun n => p n x),
      fun y => cantorJoin (fun n => q n y),fun x y => ?_⟩
    simp only [R',Set.mem_iUnion,Set.mem_preimage,F,cantorRow_join,hpq]

theorem decoder_gives_kunen {A : Type u} {R : Set (Cantor×Cantor)} (hm : MeasurableSet R) (h : Decoder A R) :
    Kunen A := fun S => rect_pullback hm (h S)

theorem each_expression_catalog {A : Type u} (h : Kunen A) (S : Set (A×A)) :
    ∃ a : Set.Iio (Ordinal.omega 1), Represent (catalog a) S := by
  obtain ⟨R,hR,p,q,hpq⟩ := each_rect_expression S (h S)
  obtain ⟨a,u,hu⟩ := catalog_covers R hR
  exact ⟨a,u ∘ p,q,fun x y => (hu (p x) (q y)).trans (hpq x y)⟩

end
end InvariantsUniversality.KunenBorel
#print axioms InvariantsUniversality.KunenBorel.decoder_gives_kunen
#print axioms InvariantsUniversality.KunenBorel.each_expression_catalog

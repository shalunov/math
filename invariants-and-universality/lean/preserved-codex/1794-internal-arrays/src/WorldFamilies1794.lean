import WorldArrays1794

/-! The range of every decoder array is an internal subset of the rule
space. Conversely any internal enumeration of a family is an array. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}


def imageIn (b f : Name B) : Name B := cut b (fun y => ⨆ x, mem (pair x y) f)

theorem image_truth (b f y : Name B) :
    Truth (mem y (imageIn b f)) (fun M G => In G y b ∧
      ∃ x : Name B, Own M x ∧ In G (pair x y) f) := by
  have h (u v : Name B) : beq u v ⊓ (⨆ x, mem (pair x u) f) ≤ ⨆ x, mem (pair x v) f := by
    rw [inf_iSup_eq]
    exact iSup_le fun x => le_iSup_of_le x
      ((inf_le_inf_right _ (pair_congr (le_top.trans (beq_refl x).ge) le_rfl)).trans
        (mem_congr_item _ _ _))
  rw [imageIn,mem_cut _ _ h]
  exact (Truth.atom _).and (Truth.some fun x => Truth.atom _)

def Images (G : Generic M B) (c : PairClosed M B) :=
  ∀ b f : World G, ∃ S : World G, ∀ y : World G,
    Belongs y S ↔ Belongs y b ∧ ∃ x : World G, Edge c f x y

theorem images : ∀ᶠ M in club, ∀ G : Generic M B, ∀ c : PairClosed M B, Images G c := by
  have h := diagonal fun b : Name B => diagonal fun f : Name B =>
    (own (imageIn b f)).and (diagonal fun y => image_truth b f y)
  filter_upwards [h] with M hm G c b f
  refine Quotient.inductionOn₂ b f ?_
  rintro ⟨a,ha⟩ ⟨r,hr⟩
  obtain ⟨ho,h'⟩ := hm _ ha _ hr
  refine ⟨value G _ ho,fun y => Quotient.inductionOn y ?_⟩
  rintro ⟨v,hv⟩
  refine (h' _ hv G).trans (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨x,hx,e⟩
    exact ⟨value G _ hx,e⟩
  · rintro ⟨x,e⟩
    induction x using Quotient.inductionOn with
    | _ w => exact ⟨_,w.property,e⟩

theorem edge_parts {c : PairClosed M B} {a b f x y : World G} (h : FunctionOn c a b f)
    (he : Edge c f x y) : Belongs x a ∧ Belongs y b := by
  have inj (p q r s : World G) : ordered c p q = ordered c r s → p = r ∧ q = s := by
    induction p using Quotient.inductionOn with
    | _ p =>
      induction q using Quotient.inductionOn with
      | _ q =>
        induction r using Quotient.inductionOn with
        | _ r =>
          induction s using Quotient.inductionOn with
          | _ s =>
            intro e
            have h' := pair_eq.mp (value_eq.mp e)
            exact ⟨value_eq.mpr h'.1,value_eq.mpr h'.2⟩
  obtain ⟨u,v,hu,hv,e⟩ := h.1 _ he
  obtain ⟨e₁,e₂⟩ := inj _ _ _ _ e
  exact ⟨e₁.symm ▸ hu,e₂.symm ▸ hv⟩

variable [Nontrivial I] {X : I → Type u} {τ : Ordinal.{u}}
namespace Domains
variable (d : Domains G κ X) (s : Indexing G I κ τ)

def catalogue : World G := value G _ (d.frame.laws.pow _ d.frame.decoderOwn).1
def indexSet : World G := value G _ s.access.named

theorem catalogue_spec : PowerOf d.rules d.catalogue := d.frame.laws.powerOf _
theorem lists_spec : SpaceOf d.frame.laws.pairs (indexSet s) d.rules (d.lists s) :=
  d.frame.laws.spaceOf _ _

omit [Nontrivial I] in
theorem slots_exact (w : World G) :
    Belongs w (indexSet s) ↔ ∃ j : Trace M τ.ToType, w = slotAt s j := by
  refine Quotient.inductionOn w ?_
  rintro ⟨x,hx⟩
  refine (s.access.range _ hx).trans ⟨?_,?_⟩
  · rintro ⟨⟨j,⟨⟩⟩,hj,e⟩
    exact ⟨⟨j,s.outKey _ hj⟩,value_eq.mpr e⟩
  · rintro ⟨j,e⟩
    exact ⟨_,s.inKey _ j.property,value_eq.mp e⟩

def ReadsWorld (D A F : World G) :=
  ∀ x : Trace M (Tuple X), ∃ t y : World G, Belongs t d.args ∧
    Edge d.frame.laws.pairs A (d.siteAt x) y ∧
    (∀ i : I, ∃ v : World G, Edge d.frame.laws.pairs F (d.faceAt x i) v ∧
      Edge d.frame.laws.pairs t (d.argAt i) v) ∧ Edge d.frame.laws.pairs D t y

def FamilyCovers (S : World G) :=
  ∀ A : World G, Belongs A d.outputs → ∃ D : World G, Belongs D S ∧
    ∃ F : World G, Belongs F d.assignments ∧ d.ReadsWorld D A F

def Indexed (S : World G) :=
  ∃ f : World G, FunctionOn d.frame.laws.pairs (indexSet s) S f ∧
    ∀ y : World G, Belongs y S → ∃ x : World G, Belongs x (indexSet s) ∧
      Edge d.frame.laws.pairs f x y

def FamilyUniversal :=
  ∃ S : World G, Belongs S d.catalogue ∧ d.Indexed s S ∧ d.FamilyCovers S

theorem family_iff (im : Images G d.frame.laws.pairs) :
    d.FamilyUniversal s ↔ d.WorldUniversal s := by
  constructor
  · rintro ⟨S,hS,⟨f,hf,hcov⟩,h⟩
    have hs := (d.catalogue_spec _).mp hS
    refine ⟨f,(d.lists_spec s _).mpr ⟨?_,?_⟩,fun A hA => ?_⟩
    · intro z hz
      obtain ⟨x,y,hx,hy,e⟩ := hf.1 _ hz
      exact ⟨x,y,hx,hs _ hy,e⟩
    · intro x hx
      obtain ⟨⟨y,hy,he⟩,hu⟩ := hf.2 _ hx
      exact ⟨⟨_,hs _ hy,he⟩,hu⟩
    · obtain ⟨D,hD,F,hF,he⟩ := h A hA
      obtain ⟨x,hx,hx'⟩ := hcov _ hD
      obtain ⟨j,rfl⟩ := (slots_exact s _).mp hx
      exact ⟨j,F,hF,D,hx',he⟩
  · rintro ⟨f,hf,h⟩
    obtain ⟨S,hs⟩ := im d.rules f
    have hv := (d.lists_spec s _).mp hf
    refine ⟨S,(d.catalogue_spec _).mpr (fun y hy => ((hs y).mp hy).1),
      ⟨f,⟨?_,?_⟩,?_⟩,fun A hA => ?_⟩
    · intro z hz
      obtain ⟨x,y,hx,hy,rfl⟩ := hv.1 z hz
      exact ⟨x,y,hx,(hs y).mpr ⟨hy,x,hz⟩,rfl⟩
    · intro x hx
      obtain ⟨⟨y,hy,e⟩,hu⟩ := hv.2 _ hx
      exact ⟨⟨y,(hs y).mpr ⟨hy,x,e⟩,e⟩,hu⟩
    · intro y hy
      obtain ⟨_,x,hx⟩ := (hs y).mp hy
      exact ⟨x,(edge_parts hv hx).1,hx⟩
    · obtain ⟨j,F,hF,D,hD,he⟩ := h A hA
      exact ⟨D,(hs _).mpr ⟨(edge_parts hv hD).2,_,hD⟩,F,hF,he⟩

end Domains

end IU1794.Extension.Internal
end

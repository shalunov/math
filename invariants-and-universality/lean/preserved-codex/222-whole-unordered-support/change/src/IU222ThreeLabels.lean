import IU222SystemPrices
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


variable {T U V₀ : N M → Real M → N M} {f g p₀ : Fn M}

structure Triple (G : M.obj) (E : Real M) (n d : N M) (T U V₀ : N M → Real M → N M) : Prop where
  span : pow (S n) < pow d
  positive : 0 < d
  single : Labeling G E n 0 d T
  double : Labeling G E n 0 (twice d) U
  stagger : Labeling G E n d (twice d) V₀

def RegularSlots (G : M.obj) (E : Real M) (n d : N M) (T U V₀ : N M → Real M → N M)
    (r : Real M) :=
  Safe E r ∧ SignedStable G n 0 d T r ∧ SignedStable G n 0 (twice d) U r ∧
    SignedStable G n d (twice d) V₀ r ∧
    ∀ i, i < n → slots T U V₀ i r < cp n (cp n n)

theorem triple_labels (ad : AD M) (o : Obstruction x n G C E)
    (a : 0 < d) (l : pow (S n) < pow d) : ∃ T U V₀, Triple G E n d T U V₀ := by
  have v : 0 < twice d := tll a (leP _ _)
  obtain ⟨T,t⟩ := labeling ad o 0 a l
  obtain ⟨U,y⟩ := labeling ad o 0 v (larger l)
  obtain ⟨W,z⟩ := labeling ad o d v (larger l)
  exact ⟨T,U,W,l,a,t,y,z⟩

theorem Triple.indices (t : Triple G E n d T U V₀) : Indices M (slots T U V₀) :=
  slotsD t.single.fixed.1 t.double.fixed.1 t.stagger.fixed.1

theorem Labeling.under (t : Labeling G E n b d T) :
    AE M (fun r => ∀ i, i < n → T i r < n) := by
  obtain ⟨_,_,v,z⟩ := t.cover
  exact z.imp fun _ y i l => tll (y.2 i l) v

theorem Triple.regular (t : Triple G E n d T U V₀)
    (ad : AD M) (o : Obstruction x n G C E) : AE M (RegularSlots G E n d T U V₀) := by
  have a := t.single.actions.both (t.double.actions.both t.stagger.actions)
  have u := t.single.under.both (t.double.under.both t.stagger.under)
  apply ((safe_code ad o.small).1.both (a.both u)).imp
  rintro r ⟨z,⟨i,j,g⟩,e,f,y⟩
  exact ⟨z,i,j,g,fun a l => slots_bound (e _ l) (f _ l) (y _ l)⟩

theorem Triple.budget (t : Triple G E n d T U V₀) (ad : AD M)
    (o : Obstruction x n G C E) (h : Chart k f) (l : n ≤ pow k)
    (a : Chart d g) (y : Chart (twice d) p₀) :
    AE M (fun r => RegularSlots G E n d T U V₀ r ∧
      SharedScales k f G n E (slots T U V₀) d g p₀ r ∧
      JointExpense k f G n E (slots T U V₀) d r) := by
  apply (t.regular ad o).both
  exact (three_systems ad o h l t.indices t.positive a y).imp
    fun _ w => ⟨w,joint_expense h l t.indices a y w⟩

theorem Triple.misses (t : Triple G E n d T U V₀) (ad : AD M)
    (o : Obstruction x n G C E) (h : Chart k f) (l : n ≤ pow k)
    (a : Chart d g) (y : Chart (twice d) p₀) (b u : N M) (v : 0 < u) :
    ∃ i, i < n ∧ ∀ Q, AE M Q → ∃ r, Q r ∧ RegularSlots G E n d T U V₀ r ∧
      SharedScales k f G n E (slots T U V₀) d g p₀ r ∧
      JointExpense k f G n E (slots T U V₀) d r ∧
      MissedBlocks k f G E n (slots T U V₀) b u (install (f i) r) := by
  obtain ⟨i,m,w⟩ := persistent_tag ad o h l t.indices t.positive a y
    (Expansion.no_revelation ad o) b v
  refine ⟨i,m,fun Q j => ?_⟩
  obtain ⟨r,⟨q,z⟩,c,e⟩ := w _ (j.both (t.regular ad o))
  exact ⟨r,q,z,c,joint_expense h l t.indices a y c,e⟩

end Directions
end IU222FO.Decode

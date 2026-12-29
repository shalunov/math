import RR.ModelCubeCatalog
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

open OpenMass
variable {U W : Real M}

theorem catalog_agree (v : FixedPoint (lawMap baseTape o) g)
    (b : Bureau g W) (q : Catalog W U) (a : N M) :
    CrossLe g a (rows baseTape U) a ∧ CrossLe (rows baseTape U) a g a := by
  rcases parity a with ⟨s,rfl|rfl⟩
  · have h (n x) : stageMap (lawMap baseTape o) n (cp x (ev s)) = stretch (bit baseTape s) n := by
      simp only [stageMap,lawMap,lo_cp,hi_cp,div_even,ite_true]
    constructor
    · intro i j
      simp only [rows,lo_cp,hi_cp,div_even,ite_true]
      rw [stretch_swap (bit _ _)]
      exact stretch_mono _ (point_const v h i).1
    intro i j
    simp only [rows,lo_cp,hi_cp,div_even,ite_true]
    rw [stretch_swap (bit _ _)]
    exact stretch_mono _ (point_const v h j).2
  obtain ⟨r,w,rfl⟩ : ∃ r w, s = cp r w :=
    ⟨_,_,(Listing.Lottery.Shift.full_pair s).symm⟩
  by_cases e : lo w = 0
  · have h (n x) : stageMap (lawMap baseTape o) n (cp x (S (ev (cp r w)))) = stretch 1 n := by
      simp only [stageMap,lawMap,lo_cp,hi_cp,div_odd,ite_eq_right nz,e,ite_true,pow]
    constructor
    · intro i j
      simp only [rows,lo_cp,hi_cp,div_odd,ite_eq_right nz]
      apply ll (stretch_mono _ (v.2.1 _ _))
      rw [scaled_pow]
      exact stretch_mono _ (full_edge q e _ _)
    intro i j
    simp only [rows,lo_cp,hi_cp,div_odd,ite_eq_right nz]
    obtain ⟨d,t⟩ := (edge_spec U (cp r w) i).1
    apply ll (stretch_mono _ (reaches_le t))
    rw [scaled_pow]
    exact stretch_mono _ (point_const v h j).2
  have p : 0 < lo w := (zle _).resolve_left (Ne.symm e)
  have r₀ := coin_transfer (b r 0) v.1 v.2.1 (catalog_row b q p r)
  have c := value_equal v (odd_alias _ _ e r)
  have y := value_equal v (fun n z => (odd_alias _ _ e r n z).symm)
  constructor
  · apply via_middle c _ v.1
    intro i j
    simp only [rows,lo_cp,hi_cp,div_odd,ite_eq_right nz]
    exact (r₀ i j).1
  apply via_middle _ y v.1
  intro i j
  simp only [rows,lo_cp,hi_cp,div_odd,ite_eq_right nz]
  exact (r₀ i j).2

theorem catalog_point (v : FixedPoint (lawMap baseTape o) g)
    (b : Bureau g W) (q : Catalog W U) : law baseTape U = record g :=
  agree_record (rows_brackets _ _) v.1 (fun a => (catalog_agree v b q a).2)
    (fun a => (catalog_agree v b q a).1)

/-- The tape is chosen before the catalogue. Every possible catalogue
of that tape gives exactly the same strict law record. -/
theorem law_coding (b : Real M) (o : Op M) :
    ∃ (g : Fn M) (W : Real M), FixedPoint (lawMap b o) g ∧ Coordinates (record g) ∧
      (∀ U, Catalog W U → law b U = record g) ∧ Below (Listing.graph b) (record g) ∧
      ∀ e, Hits o (record g) e →
        ∃ r, ∀ w t, BoundAt (record g) (coordinate (slot e w)) 0 (S 1) (S t) →
          ∃ y, y ≤ r ∧ Fires o (record g) e y ∧
            stretch (payoff (lo y) w) t < pow (scale (lo y)) := by
  obtain ⟨g,v,p⟩ := program_point b o
  obtain ⟨W,w⟩ := bureau v.1.inside
  obtain ⟨U,a⟩ := catalog W
  refine ⟨g,W,v,p,fun _ h => catalog_point v w h,?_,fun _ h => bounded_reply v h⟩
  rw [← catalog_point v w a]
  exact base_below _ _

end RR.Internal.Cubical

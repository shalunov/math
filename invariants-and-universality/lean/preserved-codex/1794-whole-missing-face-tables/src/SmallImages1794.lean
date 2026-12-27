import ShortSets1794

/-! All possible outputs at one row on tuples below one ordinal form a small ground set. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {A L : Obj.{u}}

def InputBox (a A j i z : Obj.{u}) := ∃ r ∈ A, z.Equiv (pairSet j r) ∧ Box a i r

theorem Ground.input_box (d : Ground V) (s : SingularData V K M)
    (ha : a ∈ V) (small : Short V K a) (hi : i ∈ K) (hv : J ∈ V) (hj : j ∈ J)
    (hA : A ∈ V) (ht : T ∈ V) (pr : Cartesian J A T) :
    ∃ Y ∈ V, Y ⊆ T ∧ Short V K Y ∧ ∀ z, z ∈ Y ↔ InputBox a A j i z := by
  have iv := d.trans s.ground hi
  have jv := d.trans hv hj
  obtain ⟨_,hp,m⟩ := d.product ha iv
  obtain ⟨_,hu,u⟩ := d.power hp
  have b := s.powers d hp (s.multiply d ha iv small (s.member_short d hi) hp m) hu u
  have fm : Formula V (InputBox a A j i) := by unfold InputBox Box; ground_formula
  obtain ⟨Y,hy,r⟩ := d.sep ht _ fm
  refine ⟨_,hy,PSet.subset_iff.mpr fun _ h => ((r _).mp h).1,b.down d s.ground hy hu ?_,?_⟩
  · apply d.map_bound hu hy (fun t z => z.Equiv (pairSet j t))
    · unfold Binary; ground_formula
    · exact fun _ _ _ _ x y e' => y.symm.trans (e'.trans (pairSet_congr (.refl _) x))
    · exact fun _ _ _ _ _ _ x y => x.trans y.symm
    · intro z h
      obtain ⟨_,hw,e',w⟩ := ((r _).mp h).2
      exact ⟨_,(u _ (d.trans hA hw)).mpr (PSet.subset_iff.mpr fun _ t =>
        (m _).mpr (w _ t)),e'⟩
  · intro z
    rw [r]
    exact ⟨And.right,fun h => ⟨(pr _).mpr
      (by obtain ⟨_,hw,e',_⟩ := h;exact ⟨_,hj,_,hw,e'⟩),h⟩⟩

def BoxImage (C a A j i t y : Obj.{u}) :=
  ∃ r ∈ A, Box a i r ∧ ∃ p ∈ C, tag3 (pairSet j r) y p ∈ t

theorem Context.small_image (l : Context V C R g e k) (s : SingularData V K M)
    (c : Catalogue V C R K D E) (ha : a ∈ V) (small : Short V K a)
    (hi : i ∈ K) (hv : J ∈ V) (hj : j ∈ J)
    (hA : A ∈ V) (ht : T ∈ V) (pr : Cartesian J A T) (hu : t ∈ V) (dec : Decision T K g t f k) :
    ∃ W ∈ V, Short V K W ∧ ∀ y, y ∈ W ↔ y ∈ K ∧ BoxImage C a A j i t y := by
  have hk := s.ground
  have d := l.d
  have mv := d.trans hk s.short
  have om := s.ordinal.element s.short
  obtain ⟨Y,hy,sub,m,h⟩ := d.input_box s ha small hi hv hj hA ht pr
  obtain ⟨_,_,pool⟩ := d.rank_pool hk mv
  obtain ⟨_,hl,_,lin⟩ := d.ordinal_order hk s.ordinal
  obtain ⟨_,hb,u⟩ := d.product hy mv
  obtain ⟨W,hw,r,le⟩ := d.uniform l.c hk hy mv om hu pool hl lin hb u
    (fun _ hx => l.short_row c s.ordinal s.initial mv om s.sequence pool hl lin ht hu
      dec _ (PSet.subset_iff.mp sub hx))
  refine ⟨_,hw,(s.multiply d hy mv m (s.member_short d s.short) hb u).down d hk hw hb le,
    fun y => (r _).trans (and_congr_right fun _ => ?_)⟩
  constructor
  · rintro ⟨_,hz,_,hp,e'⟩
    obtain ⟨_,hx,eq,v⟩ := (h _).mp hz
    exact ⟨_,hx,v,_,hp,(PSet.Mem.congr_left
      (pairSet_congr (pairSet_congr eq (.refl _)) (.refl _))).mp e'⟩
  · rintro ⟨_,hx,v,p⟩
    exact ⟨_,(h _).mpr ⟨_,hx,.refl _,v⟩,p⟩

end IU1794.Extension.Internal.Ordinary.Total
end

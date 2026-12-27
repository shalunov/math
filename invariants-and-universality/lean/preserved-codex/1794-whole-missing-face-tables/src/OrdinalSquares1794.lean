import SquareRanks1794

/-! The internal square theorem from the strong limit onwards. This
argument does not require regularity or strong limit at the power ordinal. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

theorem Squared.move (h : Squared V K) (e' : K.Equiv Q) : Squared V Q := by
  simpa only [Squared,Cartesian,SetAtMost,PSet.Mem.congr_right e'] using h

theorem Ground.square_limit (d : Ground V) (hk : K ∈ V) (o : OrdinalDomain K)
    (init : SetInitial V K) (lim : StrongLimitCode V K) (co : Cofinal V M K) : Squared V K := by
  apply (d.grid_compare hk o _).resolve_right (not_not.mpr init)
  intro m hm
  obtain ⟨_,_,_,u⟩ := co
  obtain ⟨_,_,b,hb,_,mb⟩ := u _ hm
  have aux (x) (h : Weak x m) : x ∈ b :=
    h.elim (fun e' => (o.element hb).trans mb e') (fun e' => (PSet.Mem.congr_left e').mpr mb)
  have bv := d.trans hk hb
  obtain ⟨_,ht,prod⟩ := d.product bv bv
  exact ⟨_,ht,fun _ _ _ _ a b' => (prod _).mpr ⟨_,aux _ a,_,aux _ b',.refl _⟩,
    d.short_product o hk lim hb hb ht prod⟩

theorem Ground.square_above (d : Ground V) (hk : K ∈ V) (init : SetInitial V K)
    (sq : Squared V K) (ha : a ∈ K) (hb : b ∈ K) (ne : ¬a.Equiv b) (ht : T ∈ V)
    (o : OrdinalDomain T) (kt : K ∈ T) : Squared V T := by
  induction T using PSet.mem_wf.induction with
  | h T ih =>
    have step (m) (hm : m ∈ T) : m ∈ K ∨ (Squared V m ∧ K ⊆ m) := by
      rcases o.linear _ hm _ kt with u|u|u
      · exact .inl u
      · exact .inr ⟨sq.move u.symm,PSet.subset_iff.mpr fun _ h =>
          (PSet.Mem.congr_right u).mpr h⟩
      · exact .inr ⟨ih _ hm (d.trans ht hm) (o.element hm) u,
          PSet.subset_iff.mpr fun _ h => (o.element hm).trans u h⟩
    have sm : SegmentsSmall V T := by
      intro m hm
      rcases step _ hm with h|⟨s,sub⟩
      · obtain ⟨_,hz,prod,le⟩ := sq
        have aux (x) (w : Weak x m) : x ∈ K := w.elim (fun e => (o.element kt).trans h e)
          (fun e' => (PSet.Mem.congr_left e').mpr h)
        exact ⟨_,hz,fun _ _ _ _ u v =>
          (prod _).mpr ⟨_,aux _ u,_,aux _ v,.refl _⟩,_,kt,le⟩
      · have mv := d.trans ht hm
        obtain ⟨y,hy,r,le⟩ := d.plus_one mv s (PSet.subset_iff.mp sub ha)
          (PSet.subset_iff.mp sub hb) ne
        obtain ⟨_,hz,prod⟩ := d.product hy hy
        exact ⟨_,hz,fun _ _ _ _ u v => (prod _).mpr
          ⟨_,(r _).mpr u,_,(r _).mpr v,.refl _⟩,_,hm,d.square_le mv s hy hy le le hz prod⟩
    rcases d.grid_compare ht o sm with h|h
    · exact h
    unfold SetInitial at h
    obtain ⟨j,n⟩ := not_forall.mp h
    obtain ⟨hj,u⟩ := Classical.not_imp.mp n
    have le := not_not.mp u
    have jv := d.trans ht hj
    rcases step j hj with jk|⟨s,_⟩
    · exact (init _ jk (d.compose hk ht jv
        (d.inclusion hk ht (PSet.subset_iff.mpr fun _ h => o.trans kt h)) le)).elim
    obtain ⟨_,hz,prod⟩ := d.product ht ht
    exact ⟨_,hz,prod,d.compose hz jv ht (d.square_le jv s ht ht le le hz prod)
      (d.inclusion jv ht (PSet.subset_iff.mpr fun _ h => o.trans hj h))⟩

theorem Ground.short_times (d : Ground V) (hk : K ∈ V) (init : SetInitial V K)
    (sq : Squared V K) (ha : a ∈ K) (hb : b ∈ K) (ne : ¬a.Equiv b)
    (hq : Q ∈ V) (o : OrdinalDomain Q) (kq : K ∈ Q) (hj : J ∈ Q)
    (hc : C ∈ V) (le : SetAtMost V C K) (ht : T ∈ V) (prod : Cartesian J C T) :
    ∃ i ∈ Q, SetAtMost V T i := by
  have jv := d.trans hq hj
  have refl (x) (hx : x ∈ V) := d.inclusion hx hx (PSet.subset_iff.mpr fun _ h => h)
  rcases o.linear _ hj _ kq with h|h|h
  · exact ⟨_,kq,d.square_le hk sq jv hc
      (d.inclusion jv hk (PSet.subset_iff.mpr fun _ t => (o.element kq).trans h t)) le ht prod⟩
  · exact ⟨_,kq,d.square_le hk sq jv hc
      (d.inclusion jv hk (PSet.subset_iff.mpr fun _ t => (PSet.Mem.congr_right h).mp t)) le ht prod⟩
  · have kj := d.inclusion hk jv (PSet.subset_iff.mpr fun _ t => (o.element hj).trans h t)
    exact ⟨_,hj,d.square_le jv (d.square_above hk init sq ha hb ne jv (o.element hj) h)
      jv hc (refl _ jv) (d.compose hc hk jv le kj) ht prod⟩

end IU1794.Extension.Internal.Ordinary.Total
end

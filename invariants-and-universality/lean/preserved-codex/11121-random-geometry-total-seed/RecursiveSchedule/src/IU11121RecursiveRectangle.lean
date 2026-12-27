import IU11121RecursiveMass
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {a₁ i₁ t₁ A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
         {a₂ i₂ t₂ A₂ B₂ C₂ x₂ y₂ v₂ : W'.obj}
variable {z₁ : W.obj} {z₂ : W'.obj}

theorem product_forward (mx : Matches R R' Q x₁ x₂) (my : Matches R R' Q y₁ y₂)
    (h : CutProduct W x₁ y₁ z₁) (h' : CutProduct W' x₂ y₂ z₂)
    (q : V.obj) (m : W.mem (R.old q) z₁) : W'.mem (R'.old q) z₂ := by
  obtain ⟨a,b,pa,pb,rfl⟩ := read_pos ((old_positive R q).mp (h.2.2.1.2.1 _ m).1)
  rw [num_frac] at m ⊢
  obtain ⟨u,hu,lt⟩ := (h.2.2.2 _ _ ((num_pos R).mpr pa) ((num_pos R).mpr pb)).mp m
  obtain ⟨l,rfl⟩ := num_onto R u
  have hl := (num_pos R).mp hu
  obtain ⟨c,ac,bc⟩ := index_match mx h.1 hl
  obtain ⟨d,ad,bd⟩ := index_match my h.2.1 hl
  have ev : a*(l*l) < c*d*b := by
    rw [← num_lt R]
    simp only [num_mul,← ac,← ad]
    exact lt
  refine (h'.2.2.2 _ _ ((num_pos R').mpr pa) ((num_pos R').mpr pb)).mpr
    ⟨_,(num_pos R').mpr hl,?_⟩
  rw [bc,bd,← num_mul,← num_mul,← num_mul,← num_mul,num_lt]
  exact ev

theorem match_product (sq : ProdSet V.toSets V.omega V.omega Q)
    (mx : Matches R R' Q x₁ x₂) (my : Matches R R' Q y₁ y₂)
    (h : CutProduct W x₁ y₁ z₁) (h' : CutProduct W' x₂ y₂ z₂) :
    Matches R R' Q z₁ z₂ :=
  ⟨cut_base sq h.2.2.1,cut_base sq h'.2.2.1,fun q =>
    ⟨product_forward mx my h h' q,product_forward mx.symm my.symm h' h q⟩⟩

theorem match_full (sq : ProdSet V.toSets V.omega V.omega Q)
    (cx : Cut W.toSets x₁) (cy : Cut W'.toSets x₂)
    (u : UnitOne W.toSets x₁) (v : UnitOne W'.toSets x₂) : Matches R R' Q x₁ x₂ :=
  ⟨cut_base sq cx,cut_base sq cy,fun q => (old_unit R u q).trans (old_unit R' v q).symm⟩

theorem match_empty (R : RandomOver V W k) (R' : RandomOver V W' l) (Q) :
    Matches R R' Q W.empty W'.empty :=
  ⟨fun _ h => (W.laws.empty_spec _ h).elim,fun _ h => (W'.laws.empty_spec _ h).elim,
    fun _ => iff_of_false (W.laws.empty_spec _) (W'.laws.empty_spec _)⟩

theorem probability_diff (pr : Probability V.toSets i b μ)
    (ha : V.mem a b) (ht : V.mem t b) (ta : V.sub t a) (dr : Diff V.toSets a t r) :
    V.mem r b ∧ Add V.toSets (V.app μ t) (V.app μ r) (V.app μ a) := by
  have hr := pr.1.2.2.1 _ _ _ ha ht dr
  refine ⟨hr,pr.2.2.2.2.2.1 _ _ _ ht hr (fun _ m h => ((dr _).mp h).2 m) ?_⟩
  intro z
  rw [dr]
  have := ta z
  tauto

end
end IU11121.Spectra.Recursive

import IU11121RecursiveArithmetic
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

theorem match_add (mx : Matches R R' Q x₁ x₂) (my : Matches R R' Q y₁ y₂)
    (mz : Matches R R' Q z₁ z₂) (cx : Cut W.toSets x₁) (cy : Cut W.toSets y₁)
    (cz : Cut W.toSets z₁) (add : Add W.toSets x₁ y₁ z₁) : Add W'.toSets x₂ y₂ z₂ := by
  have both (u : N W') (hu : 0 < u) :
      idx W' x₂ u + idx W' y₂ u ≤ idx W' z₂ u + 1 ∧
      idx W' z₂ u ≤ idx W' x₂ u + idx W' y₂ u + 2 := by
    obtain ⟨m,rfl⟩ := num_onto R' u
    have hm := (num_pos R').mp hu
    obtain ⟨a,ax,bx⟩ := index_match mx cx hm
    obtain ⟨b,ay,by'⟩ := index_match my cy hm
    obtain ⟨c,az,bz⟩ := index_match mz cz hm
    have h := sum_grid cx cy cz add ((num_pos R).mpr hm)
    have z : a + b ≤ c + 1 ∧ c ≤ a + b + 2 := by
      rw [← num_le R,← num_le R (a := c)]
      simp only [num_add,num_one,num_two,← ax,← ay,← az]
      exact h
    rw [← num_le R',← num_le R' (a := c)] at z
    simp only [num_add,num_one,num_two,← bx,← by',← bz] at z
    exact z
  exact grid_sum (mx.cut cx) (my.cut cy) (mz.cut cz) 1 2 (fun _ h => (both _ h).1)
    (fun _ h => (both _ h).2)

theorem cancel_add (cx : Cut V.toSets x) (cy : Cut V.toSets y)
    (cu : Cut V.toSets u) (cz : Cut V.toSets z)
    (h : Add V.toSets x y z) (l : Add V.toSets x u z) : y = u := by
  have aux (a b c d : N V) (lo : a+b ≤ d+1) (hi : d ≤ a+c+2) : b ≤ c+(2+1) := by
    have e := lo.trans (add_le_add_left hi 1)
    rw [add_assoc a c 2, add_assoc a,add_assoc c] at e
    exact le_of_add_le_add_left e
  refine small_eq cy cu (2+1) (2+1) ?_
  intro m hm
  have a := sum_grid cx cy cz h hm
  have b := sum_grid cx cu cz l hm
  exact ⟨aux _ _ _ _ a.1 b.2,aux _ _ _ _ b.1 a.2⟩

theorem raise_cut (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (cx : Cut W'.toSets x₂) : ∃ x, Matches R R' Q x x₂ :=
  sp.raise cs (V.omega_square sq) ⟨_,(prod_mem sq).mpr
    ⟨V.laws.infinity.1.1,V.laws.infinity.1.1⟩⟩ (cut_base (R := R') sq cx)

theorem match_difference (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (mx : Matches R R' Q x₁ x₂) (mz : Matches R R' Q z₁ z₂)
    (cx : Cut W.toSets x₁) (cy : Cut W.toSets y₁) (cz : Cut W.toSets z₁)
    (cy' : Cut W'.toSets y₂)
    (e : Add W.toSets x₁ y₁ z₁) (e' : Add W'.toSets x₂ y₂ z₂) :
    Matches R R' Q y₁ y₂ := by
  obtain ⟨u,mu⟩ := raise_cut sp cs sq cy'
  have cu := mu.symm.cut cy'
  have h := match_add mx.symm mu.symm mz.symm (mx.cut cx) cy' (mz.cut cz) e'
  exact (cancel_add cx cy cu cz e h).symm ▸ mu

end
end IU11121.Spectra.Recursive

import IU11121RowsUlamMatrix
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}

open IU16410.CohenRealization

theorem disjoint_pieces (mat : UlamMatrix V F) (md : V.mem d V.omegaTwo)
    (p : UlamPiece V V.omegaOne F a i d) (q : UlamPiece V V.omegaOne F b i d) : a = b := by
  obtain ⟨_,mf⟩ := mat.1
  obtain ⟨_,ad,f,k,u⟩ := p
  obtain ⟨_,bd,g,l,v⟩ := q
  rw [← map_at mf k] at u
  rw [← map_at mf l] at v
  obtain ⟨m,inj⟩ := mat.2 _ md
  exact inj a b ad bd ((map_at m u).trans (map_at m v).symm)

theorem stationary_split (V : ZFCModel.{0}) : ∃ Z, Forcing.Split V.toSets Z := by
  obtain ⟨F,mat⟩ := ulam_matrix V
  obtain ⟨r,hr⟩ := V.relate V.omegaTwo V.omegaOne
    (push V.omegaTwo (push V.omegaOne (push V.empty (V.env F))))
    (fun z => StationaryPiece V (z 2) (z 3) (z 4) (z 5) (z 0) (z 1))
    (stationary_pieceD V 5 6 7 8 0 1)
  obtain ⟨g,mg,stat⟩ := select hr (fun _ m => stationary_color mat m)
  have repeatColor : ∃ a b, V.mem a V.omegaTwo ∧ V.mem b V.omegaTwo ∧
      V.app g a = V.app g b ∧ a ≠ b := by
    by_contra no
    exact smaller V.laws.omegaTwo_spec.1 V.laws.omegaTwo_spec.2.1
      ⟨g,mg,fun a b ma mb eq => Classical.byContradiction fun ne => no ⟨a,b,ma,mb,eq,ne⟩⟩
  obtain ⟨a,b,ma,mb,eq,ne⟩ := repeatColor
  obtain ⟨Z,hZ⟩ := V.cut V.omegaTwo
    (push V.omegaOne (push F (push a (V.env (V.app g a))))) _ (ulam_pieceD V 1 2 3 4 0)
  have mem (d) : V.mem d Z ↔ V.mem d V.omegaTwo ∧ UlamPiece V V.omegaOne F a (V.app g a) d := hZ d
  refine ⟨Z,fun _ m => ((mem _).mp m).1,fun _ m => first_cofinality.mp ((mem _).mp m).2.1,?_⟩
  intro C cl
  have sa : StationaryPiece V V.omegaTwo V.omegaOne V.empty F a (V.app g a) := stat _ ma
  have sb : StationaryPiece V V.omegaTwo V.omegaOne V.empty F b (V.app g b) := stat _ mb
  rw [← eq] at sb
  obtain ⟨i,mi,u⟩ := sa _ cl
  obtain ⟨j,mj,v⟩ := sb _ cl
  exact ⟨⟨i,mi,(mem _).mpr ⟨cl.1 _ mi,u⟩⟩,
    j,mj,first_cofinality.mp v.1,fun m => ne (disjoint_pieces mat (cl.1 _ mj) ((mem _).mp m).2 v)⟩

theorem split_iteration (h : ConZFC) :
    ∃ V : ZFCModel.{0}, Countable V.obj ∧ V.GCH ∧ ∃ Z, Forcing.Split V.toSets Z ∧
      ∃ d : MeasuredIteration V Z V.omegaTwo, ∃ G, V.empty ∈ G ∧
        ∃ g : Generic d.order G, Countable (extension d.presentation g).obj ∧
          StandardApp (extension d.presentation g) ∧
          (∀ x, ∃ t, (extension d.presentation g).Val (filterObj d.presentation g)
            (check d.presentation g t) x) ∧
          ∀ s φ, Formula.holds (extension d.presentation g).mem (g.name ∘ s) φ ↔
            Forcing.Seen G (Forcing.Forces d.order s φ) := by
  obtain ⟨V,ct,gch⟩ := gch_ground h
  obtain ⟨Z,split⟩ := stationary_split V
  exact ⟨V,ct,gch,Z,split,omegaTwo_extension V Z⟩

end
end IU11121.Spectra.FreshRows

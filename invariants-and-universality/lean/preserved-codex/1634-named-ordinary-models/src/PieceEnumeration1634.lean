import PieceMatrix1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (U : Space M) {X Y Z W D A B E P G K F S H I L R J Q V T C O a b c n i j k m x y z w : ZFSet.{u}}

def Numbers3 (M V i j k t : ZFSet.{u}) :=
  ∃ h ∈ M, h = pair i j ∧ pair (pair h k) t ∈ V

def SectionBook (M n Y V L Q : ZFSet.{u}) :=
  relation omega (prod Y Y) (fun t p =>
    ∃ i ∈ omega, ∃ j ∈ omega, ∃ k ∈ omega, Numbers3 M V i j k t ∧
      ∃ x ∈ Y, ∃ y ∈ Y, ∃ z ∈ Y, p = pair x y ∧
        (∃ h ∈ M, h = pair n i ∧ pair (pair x h) z ∈ L) ∧
        (∃ h ∈ M, ∃ u ∈ M, h = pair j k ∧ u = pair z y ∧ pair h u ∈ Q))

include U in
set_option maxHeartbeats 6600000 in
theorem section_book_in (wm : omega ∈ M) (nm : n ∈ M) (ym : Y ∈ M)
    (vm : V ∈ M) (lm : L ∈ M) (qm : Q ∈ M) : SectionBook M n Y V L Q ∈ M := by
  have w := ((((two vm lm).cons qm).cons ym).cons nm).cons wm
  have v := (w.cons (U.prod ym ym)).cons wm
  exact relation_mem U wm (U.prod ym ym) w (by unfold Numbers3; space_def U v)

include U in
theorem section_book_iff {t} (wm : omega ∈ M) (y' : Pow M omega Y)
    (e : Slices Y V L) (a : n ∈ omega) (b : t ∈ omega) (c : x ∈ Y) (d : y ∈ Y) :
    pair t (pair x y) ∈ SectionBook M n Y V L (PieceMatrix M Y W) ↔
      ∃ i ∈ omega, ∃ j ∈ omega, ∃ k ∈ omega, pair (pair (pair i j) k) t ∈ V ∧
        ClosedPiece M omega digits ∅ one W j k (SliceCode V x (pair n i)) y := by
  constructor
  · intro m
    obtain ⟨_,_,i,f,j,g,k,h,⟨_,_,rfl,o⟩,_,_,_,_,z,z',q,⟨_,_,rfl,w⟩,
      _,_,_,_,rfl,rfl,l⟩ := rel_mem.mp m
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    obtain rfl := (e.2 _ c _ (pair_mem_prod.mpr ⟨a,f⟩) z).mp w
    exact ⟨_,f,_,g,_,h,o,(matrix_pieces_eq U wm y'.1 g h z' d).mp l⟩
  rintro ⟨i,f,j,g,k,h,o,m⟩
  have gm := U.prod wm wm
  have r := pair_mem_prod.mpr ⟨a,f⟩
  have l := (e.2 _ c _ r _).mpr rfl
  have z' := (pair_mem_prod.mp (e.1.1 l)).2
  exact rel_mem.mpr ⟨b,pair_mem_prod.mpr ⟨c,d⟩,_,f,_,g,_,h,
    ⟨_,U.down gm (pair_mem_prod.mpr ⟨f,g⟩),rfl,o⟩,_,c,_,d,_,z',rfl,⟨_,U.down gm r,rfl,l⟩,_,
    U.down gm (pair_mem_prod.mpr ⟨g,h⟩),_,
    U.down (U.prod y'.1 y'.1) (pair_mem_prod.mpr ⟨z',d⟩),rfl,rfl,
    (matrix_pieces_eq U wm y'.1 g h z' d).mpr m⟩

end IU1634.Internal

import IU11121RowsPaste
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


def RowIn (V : ZFCModel.{0}) (r z : V.obj) :=
  ∃ x y, V.mem x r ∧ z = V.ordered x y

def SomeCell (V : ZFCModel.{0}) (J z : V.obj) :=
  ∃ A, V.mem A J ∧ V.mem z A

def Portion (V : ZFCModel.{0}) (r J t : V.obj) :=
  ∀ z, V.mem z t ↔ RowIn V r z ∧ SomeCell V J z

def GraphPortion (V : ZFCModel.{0}) (s h J u : V.obj) :=
  ∀ x, V.mem x u ↔ V.mem x s ∧ SomeCell V J (V.ordered x (V.app h x))

def ExactPortion (V : ZFCModel.{0}) (b μ d ν r s h J : V.obj) :=
  ∃ t u, V.mem t d ∧ V.mem u b ∧ Portion V r J t ∧ GraphPortion V s h J u ∧
    qty V μ u = qty V ν t

def Allocation (V : ZFCModel.{0}) (i b μ y c d f ν D r s h : V.obj) :=
  V.mem s b ∧ V.sub s r ∧ Part V i b μ y c f h s ∧
    (∀ x, V.mem x s → SomeCell V D (V.ordered x (V.app h x))) ∧
    ∀ J, V.sub J D → ExactPortion V b μ d ν r s h J

def Allocated (V : ZFCModel.{0}) (i b μ y c d f ν D : V.obj) :=
  ∀ r, V.mem r b → ∃ s h, Allocation V i b μ y c d f ν D r s h

def CellFamily (V : ZFCModel.{0}) (d D : V.obj) :=
  V.sub D d ∧ ∀ a a', V.mem a D → V.mem a' D → a ≠ a' → Disjoint V.toSets a a'

theorem row_at : RowIn V r (V.ordered x z) ↔ V.mem x r := by
  constructor
  · rintro ⟨u,v,m,e⟩
    exact (ordered_inj (M := V) e).1.symm ▸ m
  exact fun m => ⟨_,_,m,rfl⟩

theorem row_disjoint (dis : Disjoint V.toSets r s) (m : RowIn V r z) (h : RowIn V s z) :
    False := by
  obtain ⟨x,y,mx,rfl⟩ := m
  exact dis _ mx (row_at.mp h)

theorem row_union : RowIn V (joinE V r s) z ↔ RowIn V r z ∨ RowIn V s z := by
  constructor
  · rintro ⟨x,y,m,rfl⟩
    rw [row_at,row_at]
    exact (onJ _ _ _ _).mp m
  rintro (⟨x,y,m,rfl⟩|⟨x,y,m,rfl⟩)
  · exact row_at.mpr ((onJ _ _ _ _).mpr (.inl m))
  exact row_at.mpr ((onJ _ _ _ _).mpr (.inr m))

theorem allocated_empty (pr : Probability V.toSets i b μ)
    (prod : Product V.toSets i b y c p d) (mf : V.Map f i y)
    (gr : Graph V.toSets i b y p d μ f ν) :
    Allocated V i b μ y c d f ν V.empty := by
  obtain ⟨x,mx⟩ := inhabited_of_ne (V := V) (show i ≠ V.empty from fun h =>
    probability_full pr ((congrArg (V.app μ) h).trans pr.2.2.2.1))
  obtain ⟨g,mg⟩ := constant_measurable pr.1 (mf.2 _ mx).1 c
  intro r _
  have me := sigma_empty pr.1
  have mt := sigma_empty prod.2.1
  refine ⟨V.empty,g,me,fun _ m => (V.laws.empty_spec _ m).elim,
    ⟨mg,fun _ _ h _ => by rw [empty_bound (V := V) h,pr.2.2.2.1]⟩,
    fun _ m => (V.laws.empty_spec _ m).elim,?_⟩
  intro J sub
  refine ⟨V.empty,V.empty,mt,me,?_,?_,?_⟩
  · exact fun z => iff_of_false (V.laws.empty_spec z)
      (fun ⟨_,a,m,_⟩ => V.laws.empty_spec a (sub _ m))
  · exact fun z => iff_of_false (V.laws.empty_spec z) (fun h => V.laws.empty_spec _ h.1)
  rw [(qty_zero (probability_charge pr).1 me).mpr pr.2.2.2.1,
    (qty_zero (probability_charge gr.1).1 mt).mpr gr.1.2.2.2.1]

end
end IU11121.Spectra.FreshRows

import IU11121RowsRootMeeting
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

theorem generic_matrix (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (P : Presentation (InternalTree.order V.toSets κ Φ N))
    (g₀ : Generic (InternalTree.order V.toSets κ Φ N) G₀) :
    ∃ F, GenericMatrix V G₀ (extension P g₀) (check P g₀) F := by
  let M := extension P g₀
  let ι := check P g₀
  have h : BaseChange V M ι := ground_change P g₀
  let G : M.obj := filterObj P g₀
  have gen (z) : M.mem z G ↔ ∃ p ∈ G₀, ι p = z := filter_mem P g₀ _
  obtain ⟨R,rr⟩ := M.relate M.omega (ι (tower V V.omega 3)) (M.env G)
    (fun z => ∃ p, M.mem p (z 2) ∧ RootValue M p (z 0) (z 1))
    (by unfold RootValue LeastNode; sets16410)
  obtain ⟨F,mf,ev⟩ := select rr (by
    intro t mt
    obtain ⟨i,mi,rfl⟩ := h.naturals mt
    obtain ⟨p,mp,w,mw,root⟩ := root_meeting std sc g₀ mi
    obtain ⟨T,r,tree,_,_⟩ := g₀.valid p mp
    exact ⟨_,(h.mem _ _).mpr mw,_,(gen _).mpr ⟨p,mp,rfl⟩,(h.root tree).mpr ((root_value tree).mp root)⟩)
  refine ⟨F,⟨_,mf⟩,?_⟩
  intro i mi
  have mi' := (h.nat i).mpr mi
  obtain ⟨v,mv,root⟩ := ev _ mi'
  obtain ⟨p,mp,rfl⟩ := (gen _).mp mv
  obtain ⟨T,r,tree,_,_⟩ := g₀.valid p mp
  obtain ⟨w,mw,eq⟩ := (h.members _ _).mp (mf.2 _ mi').1
  rw [← eq] at root
  exact ⟨p,mp,w,(root_value tree).mpr ((h.root tree).mp root),eq.symm⟩

def StarMatrix (V : ZFCModel.{0}) (N F : V.obj) :=
  (∃ Y, V.Map F V.omega Y) ∧ ∀ i, V.mem i V.omega → V.Map (V.app F i) (V.app N i) V.two

def MatrixValue (V : ZFCModel.{0}) (F x y : V.obj) :=
  ∀ i, V.mem i V.omega → V.app (V.app F i) (V.app x i) = V.app y i

theorem star_matrix (sc : Scale V.toSets Φ N)
    (g₀ : Generic (InternalTree.order V.toSets .star Φ N) G₀)
    (h : BaseChange V W ι) {F : W.obj} (mat : GenericMatrix V G₀ W ι F) :
    StarMatrix W (ι N) F := by
  refine ⟨mat.1,?_⟩
  intro t mt
  obtain ⟨i,mi,rfl⟩ := h.naturals mt
  obtain ⟨p,mp,w,root,eq⟩ := mat.2 i mi
  obtain ⟨T,r,tree,_,_⟩ := g₀.valid p mp
  have mw : V.Map w (V.app N i) V.two := (root_coordinate sc g₀ mp tree mp root).1
  rw [eq,h.app sc.2.1 mi,← h.two]
  exact h.map mw

theorem fits_matrix (sc : Scale V.toSets Φ N)
    (g₀ : Generic (InternalTree.order V.toSets .star Φ N) G₀)
    (h : BaseChange V W ι) {F : W.obj} (mat : GenericMatrix V G₀ W ι F)
    (dx : DigitWord V N V.omega x) (my : V.Map y V.omega V.two)
    (mq : q ∈ G₀) (tree : InternalTree.Tree V.toSets .star Φ N q U r)
    (fit : ∀ s, V.mem s U → FitsOutput V true s x y) :
    MatrixValue W F (ι x) (ι y) := by
  intro j mj
  obtain ⟨i,mi,rfl⟩ := h.naturals mj
  obtain ⟨p,mp,w,root,eq⟩ := mat.2 i mi
  obtain ⟨mw,s,ms,edge⟩ := root_coordinate sc g₀ mq tree mp root
  have mv : V.Map w (V.app N i) V.two := mw
  rw [eq,h.app dx.1 mi,h.app my mi,h.app mv (dx.2 _ mi),fit s ms i w edge]

end
end IU11121.Spectra.FreshRows

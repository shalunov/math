import IU11121RowsCellHeight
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

def ShapedGraph (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N q : V.obj) :=
  ∀ t, V.mem t q → ∃ s k z, CellShape V κ Φ N s k z ∧ t = V.ordered s z

theorem tree_shaped (tree : InternalTree.Tree V.toSets κ Φ N p T r) :
    ShapedGraph V κ Φ N p := by
  intro t mt
  obtain ⟨_,mp⟩ := tree.1
  obtain ⟨s,ms,eq⟩ := mp.1 _ mt
  obtain ⟨_,_,k,n,g,P,cell,nd,cr,_⟩ := tree.2.2 _ ms
  exact ⟨s,k,_,⟨nd,n,g,P,cr,cell⟩,eq⟩

theorem shaped_pair (sh : ShapedGraph V κ Φ N p) (pr : V.atPair p s z) :
    ∃ k, CellShape V κ Φ N s k z := by
  obtain ⟨u,k,b,sb,e⟩ := sh _ pr
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
  exact ⟨k,sb⟩

theorem level_pair (sh : ShapedGraph V κ Φ N p) (nd : Node V.toSets κ N s k)
    (pr : V.atPair p s z) : CellShape V κ Φ N s k z := by
  obtain ⟨j,h⟩ := shaped_pair sh pr
  exact node_level h.1 nd ▸ h

theorem shaped_bounded (sc : Scale V.toSets Φ N)
    (prod : V.Product T (tower V V.omega 10) J)
    (all : ∀ s, V.mem s T ↔ ∃ k, Node V.toSets κ N s k)
    (sh : ShapedGraph V κ Φ N p) : V.sub p J := by
  intro z mz
  obtain ⟨s,k,t,st,e⟩ := sh _ mz
  exact (prod _).mpr ⟨s,t,(all s).mpr ⟨k,st.1⟩,label_global sc st,e⟩

def MatchBelow (V : ZFCModel.{0}) (κ : Measured.Kind) (N p q L : V.obj) :=
  ∀ s k, Node V.toSets κ N s k → V.mem k L → ∀ z, (V.atPair p s z ↔ V.atPair q s z)

theorem label_cluster (std : StandardApp V) (sc : Scale V.toSets Φ N)
    {F : V.obj → V.obj → Prop} (rel : V.Rel V.omega X r F)
    (total : ∀ j, V.mem j V.omega → ∃ p, V.mem p X ∧ F j p)
    (sh : ∀ j p, V.mem j V.omega → V.mem p X → F j p → ShapedGraph V κ Φ N p) :
    ∃ q, ShapedGraph V κ Φ N q ∧ ∀ L : Iℕ V,
      ∃ j p, V.mem j V.omega ∧ V.sub L.val j ∧ V.mem p X ∧ F j p ∧ MatchBelow V κ N p q L.val := by
  obtain ⟨T,all⟩ := all_nodes std κ sc
  obtain ⟨J,prod⟩ := V.cartesian T (tower V V.omega 10)
  obtain ⟨q,qj,approx⟩ := cofinal_subset rel total J
  have sq : ShapedGraph V κ Φ N q := by
    intro z mz
    have fin : FiniteSubset V.toSets (V.singleton z) J :=
      ⟨fun i m => ((singleton_iff V.laws _ _).mp m).symm ▸ qj _ mz,fin_single V z⟩
    obtain ⟨j,p,mj,_,mp,hp,agree⟩ := approx _ fin _ V.laws.infinity.1.1
    exact sh j p mj mp hp _ ((agree _ ((singleton_iff V.laws _ _).mpr rfl)).mpr mz)
  refine ⟨q,sq,?_⟩
  intro L
  obtain ⟨S,fs,nodes⟩ := node_height_bound sc L
  obtain ⟨A,fa,labels⟩ := label_finite sc L
  obtain ⟨B,pb⟩ := V.cartesian S A
  obtain ⟨C,cc⟩ := Forcing.intersection V.laws B J
  have fin : FiniteSubset V.toSets C J := ⟨fun _ m => ((cc _).mp m).2,
    fin_sub (finite_prod fs fa pb) (fun _ m => ((cc _).mp m).1)⟩
  obtain ⟨j,p,mj,le,mp,hp,agree⟩ := approx _ fin _ L.num
  have sp := sh _ _ mj mp hp
  refine ⟨j,p,mj,le,mp,hp,?_⟩
  intro s k nd mk z
  have hit (sz : CellShape V κ Φ N s k z) : V.mem (V.ordered s z) C :=
    (cc _).mpr ⟨(pb _).mpr ⟨s,z,nodes _ _ _ nd mk,labels _ _ _ _ sz mk,rfl⟩,
      (prod _).mpr ⟨s,z,(all _).mpr ⟨_,nd⟩,label_global sc sz,rfl⟩⟩
  exact ⟨fun l => (agree _ (hit (level_pair sp nd l))).mp l,
    fun l => (agree _ (hit (level_pair sq nd l))).mpr l⟩

end
end IU11121.Spectra.FreshRows

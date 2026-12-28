import IU11121RowsInternalPrefix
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
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {κ : Measured.Kind}

/-- Both extension maps land in the final forcing quotient. The second
forcing is literally the internal tree forcing computed in the first. -/
structure EmbeddedStep (d : MeasuredIteration V Z J) (G : Set V.obj)
    (gen : Generic d.order G) (i : V.obj) (κ : Measured.Kind) where
  stage : Presentation (V:=V) (d.stages i).forcing
  pref : Generic (d.stages i).forcing (PrefixFilter d G i)
  Φ : (extension stage pref).obj
  N : (extension stage pref).obj
  scale : Scale (extension stage pref).toSets Φ N
  tree : Presentation (V:=extension stage pref)
    (InternalTree.order (extension stage pref).toSets κ Φ N)
  coordinate : Generic (InternalTree.order (extension stage pref).toSets κ Φ N)
    (CoordinateFilter d G i pref)
  carrier : tree.carrier = pref.name (d.stages i).carrier
  edges : tree.edges = pref.name (d.stages i).relation
  prefixSet : (extension d.presentation gen).obj
  prefixInside : ContainsFilter V (extension d.presentation gen) (check d.presentation gen)
    (PrefixFilter d G i) prefixSet
  before : (extension stage pref).obj → (extension d.presentation gen).obj
  base : BaseChange (extension stage pref) (extension d.presentation gen) before
  ground : ∀ x, before (check stage pref x) = check d.presentation gen x
  names : ∀ x, before (pref.name x) =
    evaluate (extension d.presentation gen) prefixSet (check d.presentation gen x)
  coordSet : (extension d.presentation gen).obj
  coordInside : ContainsFilter (extension stage pref) (extension d.presentation gen) before
    (CoordinateFilter d G i pref) coordSet
  after : (extension tree coordinate).obj → (extension d.presentation gen).obj
  tail : BaseChange (extension tree coordinate) (extension d.presentation gen) after
  commutes : ∀ x, after (check tree coordinate x) = before x
  secondNames : ∀ x, after (coordinate.name x) =
    evaluate (extension d.presentation gen) coordSet (before x)

theorem embedded_step [Countable V.obj] (gen : Generic D₀.order G₀) (mi : V.mem i J) :
    Nonempty (EmbeddedStep D₀ G₀ gen i (Forcing.kind V.toSets Z i)) := by
  obtain ⟨P,g,Φ,N,sc,val,ed,g'⟩ := stage_generic gen mi
  let M := extension P g
  let Q := InternalTree.order M.toSets (Forcing.kind V.toSets Z i) Φ N
  let R : Presentation (V:=M) Q := ⟨g.name (D₀.stages i).carrier,g.name (D₀.stages i).relation,
    val,fun x y => (edge_equiv M _ _ _).symm.trans (ed x y)⟩
  obtain ⟨H,mh⟩ := filter_inside D₀.presentation gen
  obtain ⟨T,j,k,pc,c,e⟩ := prefix_embedding gen i P g
  obtain ⟨U,mu⟩ := coordinate_object gen mi P g (ground_change D₀.presentation gen) mh pc e
  obtain ⟨l,tl,v,u⟩ := evaluation_lift R g' pc mu
  exact ⟨P,g,Φ,N,sc,R,g',rfl,rfl,T,k,j,pc,c,e,U,mu,l,tl,v,u⟩

theorem EmbeddedStep.one_step [Countable V.obj] {gen : Generic D₀.order G₀}
    (s : EmbeddedStep D₀ G₀ gen i κ) :
    CarriesFull (extension s.stage s.pref) (extension s.tree s.coordinate)
      (check s.tree s.coordinate) (extension s.stage s.pref).omega := by
  let := extension_countable s.stage s.pref
  exact preserves_cantor (normalized s.stage s.pref) s.scale s.tree s.coordinate

theorem EmbeddedStep.preserves [Countable V.obj] {gen : Generic D₀.order G₀}
    (s : EmbeddedStep D₀ G₀ gen i κ)
    (tail : CarriesFull (extension s.tree s.coordinate) (extension D₀.presentation gen)
      s.after (extension s.tree s.coordinate).omega) :
    CarriesFull (extension s.stage s.pref) (extension D₀.presentation gen)
      s.before (extension s.stage s.pref).omega := by
  have eq : s.after ∘ check s.tree s.coordinate = s.before := funext s.commutes
  rw [← eq]
  exact CarriesFull.comp (ground_change s.tree s.coordinate) s.one_step tail

end
end IU11121.Spectra.FreshRows

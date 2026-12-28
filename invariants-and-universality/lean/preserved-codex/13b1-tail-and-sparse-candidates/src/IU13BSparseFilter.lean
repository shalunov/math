import IU13BSparseCompiler
import IU13BSparsePairs

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

structure Induced (M : ZFCModel.{0}) (T C E : M.obj) (G : Set M.obj) : Prop where
  valid : ∀ p ∈ G, M.mem p C
  up : ∀ p ∈ G, ∀ q, M.atPair E p q → q ∈ G
  dir : ∀ p ∈ G, ∀ q ∈ G, ∃ u ∈ G, M.atPair E u p ∧ M.atPair E u q
  resolves : ∀ X, M.mem X T → ∃ p ∈ G, M.mem p X ∨ ∀ q, M.atPair E q p → ¬M.mem q X

theorem Induced.localize (l : Induced M T C E G) (o : Ordered M C E) (d : M.sub D T) :
    Local M C E D G := by
  refine ⟨o,l.valid,l.up,l.dir,?_⟩
  intro X h p m c
  obtain ⟨q,k,i|n⟩ := l.resolves X (d _ h)
  · exact ⟨_,k,i⟩
  obtain ⟨s,_,a,b⟩ := l.dir p m q k
  obtain ⟨r,u,j⟩ := c s a
  exact (n r (o.2.2 _ _ _ u b) j).elim

variable {yes : Bool} {θ : Formula}

theorem Decoded.value (h : Decoded M yes θ w x y T C E r K f U b t)
    (l : Induced M T C E G) (v : Visible ι I G) (m : t ∈ G) :
    Evaluated ι I yes r K f U b x y := by
  obtain ⟨tr,_,_,_,_,_,_,_,_,_,_,_,_,_,_,o,D,d,a⟩ := h
  exact evaluate (l.localize o (tr _ d)) v m a

theorem Report.real (h : Report M yes θ w x y) [Countable M.obj] :
    Certificate.Realized M yes θ w x y := by
  obtain ⟨T,C,E,r,K,f,U,b,t,tr,u,d,i,j,k,c,e,l,n,m,v,a,z,s,o,D,_,g⟩ := h
  have r₀ := expand o g
  exact ⟨T,C,E,r,K,f,U,b,t,tr,u,d,i,j,k,c,e,l,n,m,v,a,z,s,r₀,local_ask o r₀⟩

theorem full_induced (L : Presentation P) (g : Generic P G) (T : M.obj) :
    Induced M T L.carrier L.edges G := by
  refine ⟨fun _ m => (L.valid _).mpr (g.valid _ m),
    fun _ m _ e => g.weaker _ m _ ((L.edge _ _).mp e),?_,?_⟩
  · intro p a q b
    obtain ⟨r,i,u,v⟩ := g.directed p a q b
    exact ⟨r,i,(L.edge _ _).mpr u,(L.edge _ _).mpr v⟩
  intro X _
  obtain ⟨p,i,k⟩ := g.ground X
  exact ⟨p,i,k.imp_right fun l q e => l q ((L.edge _ _).mp e)⟩

end IU13B1.Sparse

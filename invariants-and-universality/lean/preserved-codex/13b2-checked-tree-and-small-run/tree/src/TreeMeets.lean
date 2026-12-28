import TreeDirect
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment FirstTrace IU11121.Forcing IU11121.Extension
variable {forms : List Formula}

def MeetsHull (W : Stock V) (A : V.obj) (G : Set V.obj) :=
  ∀ D, V.mem D A → DenseTriples W D → ∃ z, V.mem z A ∧ V.mem z D ∧ z ∈ G

theorem Direct.meets (m : Direct W A a) {G : Set V.obj} (g : Generic (tripleOrder W) G)
    (k : a ∈ G) : MeetsHull W A G := by
  intro D d e
  obtain ⟨P⟩ := triple_presentation W
  obtain ⟨B,t⟩ := V.cut P.carrier (push A (push D (V.env P.edges)))
    (fun s => ∃ y, V.mem y (s 1) ∧ V.mem y (s 2) ∧ V.atPair (s 3) (s 0) y) (by int16410)
  obtain ⟨u,b,v|v⟩ := g.ground B
  · obtain ⟨_,y,i,j,l⟩ := (t u).mp v
    exact ⟨_,i,j,g.weaker _ b _ ((P.edge _ _).mp l)⟩
  obtain ⟨z,_,s,r⟩ := g.directed _ b _ k
  obtain ⟨y,i,j,w,l,o⟩ := m.2 _ d e _ r
  exact (v w (l.trans s) ((t _).mpr ⟨(P.valid _).mpr l.1,_,i,j,(P.edge _ _).mpr o⟩)).elim

theorem Direct.joint (m : Direct W A (V.ordered a q))
    {G : Set V.obj} (g : Generic (first V) G) (k : a ∈ G)
    {Y : Set (Ext g).obj} (y : Generic (successor W g) Y) (u : (emb g).j q ∈ Y) :
    MeetsHull W A (Cross.joint W g Y) :=
  m.meets (Cross.joint_generic g y) ((Cross.joint_iff g m.1).mpr ⟨k,u⟩)

end IU13B2.Dyadic.InternalTree

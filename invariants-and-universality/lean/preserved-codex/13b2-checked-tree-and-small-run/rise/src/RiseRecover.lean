import RiseOffer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

variable {φ₀ : Formula} (M : Presentation O) (h : Generic O G)

theorem recover (k : DescribesRequest φ₀) (ops : Agency V φ₀ M.carrier M.edges a R A)
    (hit : Reading.Hits V M.carrier M.edges A G)
    (i : V.mem D₀ A) (rr : V.mem r A) (j : V.atPair r a u)
    (fn : ∀ v, V.atPair r a v → u = v) (l : V.mem w A)
    (o : Located V a R R D₀ x v b) (e : b ∈ G)
    (t : Request (extension M h) (h.name u) (h.name v) (h.name w)) :
    ∃ y v' b', Located V a R A D₀ y v' b' ∧ b' ∈ G ∧
      Request (extension M h) (h.name u) (h.name v') (h.name w) := by
  obtain ⟨p,g,m⟩ := (request_mem M h k).mp t
  obtain ⟨q,z,qb,qp⟩ := h.directed _ e _ g
  have b' := (interpret_iff M _ _ qp.1).mpr
    (monotone O _ _ ((interpret_iff M _ _ qp.2.1).mp m) qp)
  have v₀ : Offer V φ₀ M.edges a R D₀ r w q x := ⟨u,v,b,j,o,(M.edge _ _).mpr qb,b'⟩
  obtain ⟨_,y,_,n,_,_,_,j',⟨r₁,_,r₂,r₃,r₄⟩,d,c⟩ := in_hull M h ops hit i rr l z v₀
  obtain rfl := fn _ j'
  exact ⟨_,_,_,⟨r₁,n,r₂,r₃,r₄⟩,h.weaker _ y _ ((M.edge _ _).mp d),
    (request_mem M h k).mpr ⟨_,y,c⟩⟩

def Stems (V : ZFCModel.{0}) (P A : V.obj) :=
  ∃ B K, Bank V B ∧ Family V B K ∧ ∀ x, V.mem x K →
    ∃ w, V.mem w A ∧ Checked V P x w

theorem preload (V : ZFCModel.{0}) (P : V.obj) :
    ∃ S, Count V S ∧ ∀ A, V.sub S A → Stems V P A := by
  obtain ⟨W⟩ := stock_exists V
  obtain ⟨B,d,_,c⟩ := rounded_bank W
  obtain ⟨K,m⟩ := family_exists V B
  have e := finite_subsets c (T := K) (fun _ a => (m _).mp a)
  let φ : GroundRelation V := fun s x u => Checked V (s 0) x u
  have l : InternallyCodedRelation V φ := fun ι i j => dChecked V (ι 0) i j
  obtain ⟨Y,w⟩ := ground_internal_witness_bound (ground_transitive_cover V) l (V.env P) K
  obtain ⟨_,r⟩ := V.relate K Y (V.env P) (fun s => Checked V (s 2) (s 0) (s 1)) (by apply dChecked)
  obtain ⟨f,t,b⟩ := select r (fun x h => w x h (labels_total V _ _))
  obtain ⟨S,g⟩ := image_graph t
  obtain ⟨_,j,h⟩ := g e
  exact ⟨_,j,fun _ sub => ⟨_,_,d,m,fun _ i => ⟨_,sub _ ((h _).mpr ⟨_,i,rfl⟩),b _ i⟩⟩⟩

end IU13B2.Dyadic.InternalTree.Rise

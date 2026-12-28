import IU13BSparseFrame
import IU13BSparsePlace

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))

open IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short


variable {Y₀ ρ : (s₀.world g).obj}
  (v₀ : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) Y₀)
  (B₀ : Presentation (tripleOrder A₀))

def Link (Y₀ ρ : (s₀.world g).obj) :=
  let K := s₀.world g
  let e := checkInclusion s₀.site (s₀.before g)
  ∀ p, K.mem (e.j p) Y₀ → ∀ c, Triple A₀ c →
    (K.atPair ρ (e.j p) c ↔ ∀ u, V.atPair p a u →
      Refines (tripleOrder A₀) c ((s₀.before g).name u))

include v₀ B₀ in
theorem link_exists : ∃ ρ, Link s₀ g A₀ Y₀ ρ := by
  let K := s₀.world g
  let e := checkInclusion s₀.site (s₀.before g)
  obtain ⟨C,t,b⟩ := ground_transitive_cover V R
  have tr := trans_image e t
  obtain ⟨_,w,z⟩ := Fragment.Read.evaluate tr (filterObj s₀.site (s₀.before g))
  obtain ⟨ρ,k⟩ := K.relate Y₀ B₀.carrier (push (e.j a) (push w (K.env B₀.edges)))
    (fun s => ∀ u, K.atPair (s 0) (s 2) u →
      ∃ v, K.atPair (s 3) u v ∧ K.atPair (s 4) (s 1) v) (by int16410)
  refine ⟨ρ,?_⟩
  intro p i c h
  obtain ⟨p',ip,f⟩ := (v₀ _).mp i
  have eqp : p' = p := e.inj _ _ f
  subst p'
  have edge {u} (a₀ : V.atPair p a u) : K.mem (e.j u) (e.j C) :=
    (e.mem _ _).mpr (Fragment.components t (t _ (t _ b _ ip.1) _ a₀)).2
  have val {u} (a₀ : V.atPair p a u) : K.app w (e.j u) = (s₀.before g).name u :=
    ((interprets _ _ _).choose_spec _ _ _ z (edge a₀)).trans (interpret_name s₀.site (s₀.before g) u)
  refine (k.2 _ _ i ((B₀.valid _).mpr h)).trans ?_
  constructor
  · intro all u d
    obtain ⟨y,l,q⟩ := all _ ((e.graph _ _ _).mpr d)
    have eq := (map_at z.map l).symm.trans (val d)
    exact eq ▸ (B₀.edge _ _).mp q
  intro all u d
  obtain ⟨u,_,rfl⟩ := (e.members _ _).mp (Fragment.components tr
    (tr _ ((e.mem _ _).mpr (t _ b _ ip.1)) _ d)).2
  have j := (e.graph _ _ _).mp d
  exact ⟨_,(z.map.2 _ (edge j)).2,(B₀.edge _ _).mpr ((val j).symm ▸ all u j)⟩

end IU13B1.Sparse

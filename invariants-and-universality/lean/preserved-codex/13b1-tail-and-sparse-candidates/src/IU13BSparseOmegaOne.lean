import IU13BSparseEvent
import IU13BSparseMount

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
variable {M : ZFCModel.{0}} {w : Stock V} {w' : Stock M}


def TripleEvent (V : ZFCModel.{0}) {Z : Set V.obj} (w : Stock V) (z : Generic (tripleOrder w) Z)
    (B₀ : Presentation (tripleOrder w)) (A : V.obj) :=
  let K := extension B₀ z
  let b := factor_first z
  ∃ t B W, (∀ U, K.mem U t ↔ CantorOpen K U) ∧ Generated K (C K) t B ∧ K.mem W B ∧
    ∀ x y, real V x → real V y →
      (Ext b).atPair (IU13B2.Dyadic.F b) (ck b x) (ck b y) →
      (K.mem (check B₀ z x) W ↔ V.atPair A x y)

theorem omega_one [Countable V.obj] (sys : System V P L T D φ ψ)
    (z : Generic (tripleOrder w) Z) (B₀ : Presentation (tripleOrder w))
    (h : TripleEvent V w z B₀ A) : AtOne sys A := by
  obtain ⟨Q,R,J,c,d,k,G,g,j,eq,graph⟩ := mount_one sys z B₀
  let N := Cross.graph (cut_order sys.iter.orderOn k)
  obtain ⟨t,B,W,u,s,v,l⟩ := h
  obtain ⟨t',B',W',u',s',v',r⟩ := push_event j u s v
  obtain ⟨f,hf⟩ := base_graph N Q R
  refine ⟨Q,R,J,c,d,k,f,hf,G,g,t',B',W',u',s',v',?_⟩
  intro x y hx hy p
  have a := r _ (real_image (checkInclusion B₀ z) hx)
  change (extension N g).mem (j.j (check B₀ z x)) W' ↔ (extension B₀ z).mem (check B₀ z x) W at a
  rw [eq] at a
  exact a.trans (l _ _ hx hy ((graph _ _).mpr ((hf g x y hx hy).mp p)))

end IU13B1.Sparse

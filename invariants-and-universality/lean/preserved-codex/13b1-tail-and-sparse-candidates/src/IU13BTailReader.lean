import IU13BTailDigital

namespace IU13B1.Tail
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


open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode IU13B2.Dyadic.Fragment
variable {π τ : V.obj}

theorem quotient_reader (sys : System V P L T D φ ψ) (d₀ : V.mem d V.omegaTwo)
    (t : Cut V P d J) (i : V.mem a V.omegaTwo) (c : Cut V J a Q)
    (N : Presentation (internalOrder (cut_order (cut_order sys.iter.orderOn t) c)))
    (h : Generic (internalOrder (cut_order (cut_order sys.iter.orderOn t) c)) Z)
    (g : Generic (internalOrder (cut_order sys.iter.orderOn t)) G) (seg : Z = segment V G Q)
    {U₀ r₀ p₀ : (extension N h).obj} (w : Carrier (checkInclusion N h) J a Z U₀)
    (B₀ : Presentation (internalOrder (tail_order (checkInclusion N h) (cut_order sys.iter.orderOn t) w)))
    (u : Generic (internalOrder (tail_order (checkInclusion N h) (cut_order sys.iter.orderOn t) w))
      (projected (checkInclusion N h) G))
    (hp : p₀ ∈ projected (checkInclusion N h) G)
    (real₀ : ∀ {F}, ∀ z : Generic (internalOrder (tail_order (checkInclusion N h)
      (cut_order sys.iter.orderOn t) w)) F, p₀ ∈ F → real (extension B₀ z) (z.name r₀)) :
    ∃ q ∈ projected (checkInclusion N h) G, ∃ t K y, Digital B₀ t K y r₀ p₀ q := by
  let e := checkInclusion N h
  let o := cut_order sys.iter.orderOn t
  let M := Cross.graph o
  obtain ⟨p,l,rfl⟩ := hp
  obtain ⟨k,b,kp,τ,agree⟩ := tie_below o c N h M w B₀ g seg u (r := r₀) l
  obtain ⟨A,b',π,d',r,v,X,Y,Z',n,q,hq,qk,reader,_,n₀,_,s⟩ := choose sys d₀ t M g b τ
  have pr := cut_projection sys.iter (ord_mem V.laws.omegaTwo_spec.1.1 d₀) t
  have lift := lift_map e reader.domain
  rw [e.natural] at lift
  have hp₀ := u.valid _ (show e.j p ∈ projected e G from ⟨p,l,rfl⟩)
  have hq₀ := u.valid _ (show e.j q ∈ projected e G from ⟨q,hq,rfl⟩)
  have le : Refines (internalOrder (tail_order e o w)) (e.j q) (e.j p) :=
    ⟨hq₀,hp₀,(e.graph _ _ _).mpr (qk.trans kp).2.2⟩
  refine ⟨e.j q,⟨q,hq,rfl⟩,?_⟩
  apply digital B₀ (π := e.j π) (r := e.j r) (v := e.j v) (X := e.j X) (Y := e.j Y)
    lift ((digit e _).mpr ⟨n,n₀,rfl⟩) (real_image e reader.tags) le real₀
  intro F z
  obtain ⟨yes,back,scan⟩ := project_test o pr i c N h M w B₀ z reader.domain s
  refine ⟨yes,fun a => z.weaker _ (back a) _
    ⟨z.valid _ (back a),hp₀,(e.graph _ _ _).mpr kp.2.2⟩,?_⟩
  intro a j l
  rw [agree z (back a)]
  exact scan a j l

end IU13B1.Tail

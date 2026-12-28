import IU13BTailName
import IU13BTailChoose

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

variable (o : OrderOn V P L) (pr : Projections V P L)
    (i : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (N : Presentation (internalOrder (cut_order o c)))
    (h : Generic (internalOrder (cut_order o c)) Z)
    (M : Presentation (internalOrder o))
    {U₀ : (extension N h).obj} (w : Carrier (checkInclusion N h) P a Z U₀)
    (B₀ : Presentation (internalOrder (tail_order (checkInclusion N h) o w)))
    {F₀ : Set (extension N h).obj} (u₀ : Generic (internalOrder (tail_order (checkInclusion N h) o w)) F₀)

include M pr i in
theorem project_test (m : V.Map b V.omega A)
    (k : ∀ {F}, ∀ g : Generic (internalOrder o) F,
        let I := Stream V b F
        (q ∈ F → OnTrace V π d r X Y n I) ∧ (OnTrace V π d r X Y n I → p ∈ F) ∧
        (OnTrace V π d r X Y n I → ∀ j, V.mem j V.omega →
          (g.mem (check M g j) (g.name τ) ↔ Scan V π v I j))) :
    let e := checkInclusion N h
    let K := extension N h
    let I := Stream K (e.j b) F₀
    let guard := OnTrace K (e.j π) (e.j d) (e.j r) (e.j X) (e.j Y) (e.j n) I
    (e.j q ∈ F₀ → guard) ∧ (guard → e.j p ∈ F₀) ∧
      (guard → ∀ j, K.mem j K.omega →
        (u₀.mem (check B₀ u₀ j) (u₀.name (e.j τ)) ↔ Scan K (e.j π) (e.j v) I j)) := by
  obtain ⟨G,g,seg,rfl⟩ := reverse o pr i c h (checkInclusion N h) w u₀
  intro e K I guard
  have tr := stream_guard (G := G) (π := π) (d := d) (r := r) (X := X) (Y := Y) (n := n) e m
  obtain ⟨l,u,t⟩ := k g
  refine ⟨fun d => tr.mpr (l ((projected_iff e _).mp d)),
    fun d => (projected_iff e _).mpr (u (tr.mp d)),?_⟩
  intro d₀ j j₀
  obtain ⟨j,z,rfl⟩ := (digit e _).mp j₀
  obtain ⟨j',_,a',b'⟩ := name_tie o c N h M w B₀ g seg u₀
  have eq := (j'.mem (check B₀ u₀ (e.j j)) (u₀.name (e.j τ))).symm
  rw [a',b'] at eq
  exact eq.trans ((t (tr.mp d₀) _ z).trans ((to_stream (G := G) e m).scan j).symm)

end IU13B1.Tail

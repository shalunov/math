import WeftPositiveCut
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}

theorem cut_witness (sys : System V P L T D₀ φ ψ) (k : Cut V P V.omegaOne Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    (u : constraints V D) (z : (extension M g).obj)
    (m : fits (extension M g) ((checkInclusion M g).j D) z) :
    ∃ a R, V.mem a V.omegaOne ∧ V.mem V.empty a ∧ Count V a ∧ ∃ l : Cut V P a R,
      ∃ h : Generic (internalOrder (cut_order sys.iter.orderOn l)) (segment V G R),
        let N := Cross.graph (cut_order sys.iter.orderOn l)
        ∃ j : Inclusion (extension N h) (extension M g),
          (∀ i, j.j ((checkInclusion N h).j i) = (checkInclusion M g).j i) ∧
          ∃ p τ, p ∈ segment V G R ∧ j.j (h.name τ) = z ∧ demands N D τ p := by
  obtain ⟨a,R,i,e,c,l,h,j,b,y,_,rfl⟩ := positive_stage sys k M g z m.1
  let N := Cross.graph (cut_order sys.iter.orderOn l)
  obtain ⟨τ,rfl⟩ := as_name h y
  have d := fits_absolute (constraints_up u (checkInclusion N h)) j (h.name τ)
  rw [b] at d
  obtain ⟨p,w,t⟩ := force_fit N h (d.mp m)
  exact ⟨a,R,i,e,c,l,h,j,b,p,τ,w,rfl,t⟩

def inhabitedAt (M : Presentation O) (D : V.obj) :=
  ∃ G, ∃ g : Generic O G, ∃ t, fits (extension M g) ((checkInclusion M g).j D) t

theorem fits_above (M : Presentation O) (g : Generic O G)
    {O' : IU11121.Forcing.Order V.toSets} (N : Presentation O')
    (h : Generic O' (segment V G R)) (u : constraints V D)
    (w : ∃ t, fits (extension N h) ((checkInclusion N h).j D) t) :
    ∃ t, fits (extension M g) ((checkInclusion M g).j D) t := by
  obtain ⟨j,b,_⟩ := segment_inclusion M g N h
  obtain ⟨t,m⟩ := w
  have v := (fits_absolute (constraints_up u (checkInclusion N h)) j t).mpr m
  rw [b] at v
  exact ⟨_,v⟩

end IU13B2.Dyadic.InternalTree.Loom

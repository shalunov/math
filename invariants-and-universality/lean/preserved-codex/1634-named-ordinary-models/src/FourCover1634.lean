import TwoFaceBound1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c F H x y z w : ZFSet.{u}}

theorem Within.chain (o : OrdinalSet c) (t : x ∈ c) (h : Within x y) (k : Within y z) :
    Within x z := by
  rcases h with h|rfl
  · exact k.elim (fun e => .inl (o.2.1 _ t _ h _ e)) (fun e => .inl (e.symm ▸ h))
  exact k

theorem larger (o : OrdinalSet c) (u : x ∈ c) (v : y ∈ c) : Within x y ∨ Within y x := by
  rcases o.2.2 x u y v with k|k|k
  · exact .inr (.inl k)
  · exact .inr (.inr k)
  exact .inl (.inl k)

theorem max_three (o : OrdinalSet c) (u : x ∈ c) (v : y ∈ c) (t : z ∈ c) :
    Within x y ∧ Within x z ∨ Within y x ∧ Within y z ∨ Within z x ∧ Within z y := by
  rcases larger o u v with p|p
  · rcases larger o u t with q|q
    · exact .inl ⟨p,q⟩
    exact .inr (.inr ⟨q,q.chain o t p⟩)
  rcases larger o v t with q|q
  · exact .inr (.inl ⟨p,q⟩)
  exact .inr (.inr ⟨q.chain o t p,q⟩)

theorem max_four (o : OrdinalSet c) (u : x ∈ c) (v : y ∈ c) (t : z ∈ c) (r : w ∈ c) :
    Within x y ∧ Within x z ∧ Within x w ∨ Within y x ∧ Within y z ∧ Within y w ∨
    Within z x ∧ Within z y ∧ Within z w ∨ Within w x ∧ Within w y ∧ Within w z := by
  rcases max_three o u v t with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · rcases larger o u r with k|k
    · exact .inl ⟨e,f,k⟩
    exact .inr (.inr (.inr ⟨k,k.chain o r e,k.chain o r f⟩))
  · rcases larger o v r with k|k
    · exact .inr (.inl ⟨e,f,k⟩)
    exact .inr (.inr (.inr ⟨k.chain o r e,k,k.chain o r f⟩))
  rcases larger o t r with k|k
  · exact .inr (.inr (.inl ⟨e,f,k⟩))
  exact .inr (.inr (.inr ⟨k.chain o r e,k.chain o r f,k⟩))

include B in
theorem wedge_cover (h : Charts M a b F) (o : OrdinalSet a)
    (u : x ∈ b) (v : y ∈ b) (t : z ∈ b) :
    Wedge M F y z x ∨ Wedge M F x z y ∨ Wedge M F x y z := by
  have top {i j k} (a : i ∈ b) (d : j ∈ b) (e : k ∈ b)
      (p : Within i j) (q : Within i k) : Leg M F i j k ∨ Leg M F i k j := by
    obtain ⟨r,m,l⟩ := h.covers _ a _ d p
    obtain ⟨s,n,w⟩ := h.covers _ a _ e q
    have rm := B.transitive h.low m
    have sm := B.transitive h.low n
    exact (larger o m n).elim (fun k => .inl ⟨_,rm,_,sm,l,w,k⟩)
      (fun k => .inr ⟨_,sm,_,rm,w,l,k⟩)
  rcases max_three h.ord u v t with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · exact .inr ((top u v t e f).elim (fun k => .inr (.inl k)) (fun k => .inl (.inl k)))
  · exact (top v u t e f).elim (fun k => .inr (.inr (.inr k))) (fun k => .inl (.inl k))
  exact (top t u v e f).elim (fun k => .inr (.inl (.inr k))) (fun k => .inl (.inr k))

def Anchor (M F H x y z w : ZFSet.{u}) :=
  ∃ i ∈ M, ∃ j ∈ M, ∃ k ∈ M, Loc M H x y i ∧ Loc M H x z j ∧ Loc M H x w k ∧
    Wedge M F i j k
def Roof (M F H x y z w : ZFSet.{u}) :=
  Anchor M F H x y z w ∨ Anchor M F H y x z w ∨ Anchor M F H z x y w

include B in
theorem roof_cover (h : Charts M a b F) (k : Charts M b c H) (o : OrdinalSet a)
    (u : x ∈ c) (v : y ∈ c) (t : z ∈ c) (r : w ∈ c) :
    Roof M F H y z w x ∨ Roof M F H x z w y ∨ Roof M F H x y w z ∨ Roof M F H x y z w := by
  have top {i j l m} (a : i ∈ c) (d : j ∈ c) (e : l ∈ c) (f : m ∈ c)
      (p : Within i j) (q : Within i l) (s : Within i m) :
      Anchor M F H i l m j ∨ Anchor M F H i j m l ∨ Anchor M F H i j l m := by
    obtain ⟨x,bx,a₁⟩ := k.covers _ a _ d p
    obtain ⟨y,by',a₂⟩ := k.covers _ a _ e q
    obtain ⟨z,bz,a₃⟩ := k.covers _ a _ f s
    have u := B.transitive k.low bx
    have v := B.transitive k.low by'
    have t := B.transitive k.low bz
    rcases wedge_cover B h o bx by' bz with z|z|z
    · exact .inl ⟨_,v,_,t,_,u,a₂,a₃,a₁,z⟩
    · exact .inr (.inl ⟨_,u,_,t,_,v,a₁,a₃,a₂,z⟩)
    exact .inr (.inr ⟨_,u,_,v,_,t,a₁,a₂,a₃,z⟩)
  rcases max_four k.ord u v t r with ⟨i,j,l⟩|⟨i,j,l⟩|⟨i,j,l⟩|⟨i,j,l⟩
  · rcases top u v t r i j l with g|g|g
    · exact .inr (.inl (.inl g))
    · exact .inr (.inr (.inl (.inl g)))
    exact .inr (.inr (.inr (.inl g)))
  · rcases top v u t r i j l with g|g|g
    · exact .inl (.inl g)
    · exact .inr (.inr (.inl (.inr (.inl g))))
    exact .inr (.inr (.inr (.inr (.inl g))))
  · rcases top t u v r i j l with g|g|g
    · exact .inl (.inr (.inl g))
    · exact .inr (.inl (.inr (.inl g)))
    exact .inr (.inr (.inr (.inr (.inr g))))
  rcases top r u v t i j l with g|g|g
  · exact .inl (.inr (.inr g))
  · exact .inr (.inl (.inr (.inr g)))
  exact .inr (.inr (.inl (.inr (.inr g))))

end IU1634.Internal

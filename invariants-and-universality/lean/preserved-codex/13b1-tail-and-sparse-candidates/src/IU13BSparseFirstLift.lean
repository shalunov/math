import IU13BSparseCone
import IU13BSparseAssignment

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


open InternalTree.Reading
variable {Y₀ S₀ T₀ B₀ t₀ F₀ w₀ c₀ b₀ ρ : (s₀.world g).obj}
variable (k : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
  (v : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)

variable {r₀ D₀ f₀ U₀ y₀ E₀ x₀ z₁ a₁ f₁ : (s₀.world g).obj}
variable {yes : Bool} {θ : Formula}

include i d₀ in
theorem first_lift [Countable V.obj] (m : Mounted s₀ X Y U H)
    (r : Roster (s₀.world g) T₀ B₀ S₀) (o : ByExtension (s₀.world g) S₀ E₀)
    (l : Lookup (s₀.world g) S₀ ((checkInclusion s₀.site (s₀.before g)).j R)
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g)) ρ)
    (b : Decoded (s₀.world g) yes θ a₁ x₀ z₁ T₀ S₀ E₀ r₀ D₀ f₀ U₀ y₀ t₀)
    (n : Assignment (s₀.world g) S₀ f₀) (hx : real (s₀.world g) x₀) (hy : real (s₀.world g) z₁)
    (j : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k) v))
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
      ((checkInclusion s₀.site (s₀.before g)).j R) f₁) :
    let e := checkInclusion s₀.site (s₀.before g)
    let K := s₀.world g
    let B := Cross.graph (tail_order e (cut_order s₀.it.orderOn k) v)
    ∃ F h p, Represents B S₀ ρ F ∧ K.mem p Y₀ ∧ Induced K T₀ S₀ E₀ (SetOf K h) ∧
      K.mem t₀ h ∧
      (∀ {Z}, ∀ u : Generic (internalOrder (tail_order e (cut_order s₀.it.orderOn k) v)) Z,
        p ∈ Z → Pull K S₀ ρ Z = SetOf K h ∧
          Ask B u yes (translated B F r₀) (translated B F D₀) f₁
            (translated B F U₀) (translated B F y₀) x₀ z₁) ∧
      AtFull s₀ g k d₀ i yes (translated B F r₀) (translated B F D₀) f₁
        (translated B F U₀) (translated B F y₀) x₀ z₁ := by
  intro e K B
  obtain ⟨F,z⟩ := represents B S₀ ρ
  obtain ⟨h,w,q,ind,_⟩ := b.master r o
  obtain ⟨A⟩ := stock_exists K
  obtain ⟨p,u,jp,pv,slot,read⟩ := place_first s₀ g A m q.master.valid
  have a₀ := ord_mem V.laws.omegaTwo_spec.1.1 d₀
  have sub : V.sub (V.succ a) d := fun x hx =>
    ((V.mem_succ _ _).mp hx).elim (a₀.1 _ i _) (fun u => u.symm ▸ i)
  have p₀ := (v _).mpr ⟨p,⟨cut_inside s₀.right k sub _ jp,pv.2⟩,rfl⟩
  have atp := b.entry n ind q.initial
  have all {Z} (g' : Generic (internalOrder (tail_order e (cut_order s₀.it.orderOn k) v)) Z)
      (mp : e.j p ∈ Z) : Pull K S₀ ρ Z = SetOf K h ∧
          Ask B g' yes (translated B F r₀) (translated B F D₀) f₁
            (translated B F U₀) (translated B F y₀) x₀ z₁ := by
    have eq := restricted s₀ g k d₀ i v m l r q jp slot read g' mp
    have s := b.ask B g' z (eq.symm ▸ ind) (by rw [eq]; exact q.initial)
    exact ⟨eq,s.1,(j g' _ _ hx hy).mpr ⟨_,mp,(slot_iff s₀ g p _ _).mpr
      ⟨jp,_,_,_,slot,read,atp⟩⟩,s.2.2⟩
  refine ⟨F,h,e.j p,z,p₀,ind,q.initial,all,?_⟩
  have := extension_countable s₀.site (s₀.before g)
  obtain ⟨Z,g',a'⟩ := generate (internalOrder (tail_order e (cut_order s₀.it.orderOn k) v)) (p := e.j p) p₀
  exact (at_full s₀ g k d₀ i v yes _ _ _ _ _ _ _).mp ((can_iff B _ _ _ _ _ _ _ _).mpr
    ⟨Z,g',(all g' a').2⟩)

end IU13B1.Sparse

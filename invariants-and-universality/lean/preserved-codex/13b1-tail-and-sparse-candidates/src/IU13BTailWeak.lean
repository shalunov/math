import IU13BTailTest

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


variable (o : OrderOn V P L) (pr : Projections V P L)
    (i : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (h : Generic (internalOrder (cut_order o c)) Z)

include pr i h

theorem weak (v : Viable V P a Z p) (j : V.mem q P) (l : V.atPair L p q) :
    Viable V P a Z q := by
  obtain ⟨x,m⟩ := prefix_exists V q a
  obtain ⟨p₀,y,u,t⟩ := v
  obtain ⟨x₀,r,_⟩ := pr.restrict _ i _ _ j m
  have ex := prefix_early m
  have n := (pr.restrict _ i _ _ p₀ t).2.2.1 x x₀ ex (o.transitive _ _ _ p₀ j x₀ l r)
  exact ⟨j,x,h.weaker _ u _ ⟨h.valid _ u,(c _).mpr ⟨x₀,ex⟩,n⟩,m⟩

variable {W : ZFCModel.{0}} (e : Inclusion V W) {U₀ : W.obj} (w : Carrier e P a Z U₀)
    {F₀ : Set W.obj} (b₀ : Generic (internalOrder (tail_order e o w)) F₀)

include b₀ w
theorem pull_meets : Meets V P L (fun p => e.j p ∈ F₀) := by
  have inQ (p) (hp : e.j p ∈ F₀) : Viable V P a Z p := by
    obtain ⟨q,v,t⟩ := (w _).mp (b₀.valid _ hp)
    obtain rfl := e.inj _ _ t
    exact v
  refine ⟨fun p hp => (inQ p hp).1,?_,?_,?_,?_⟩
  · obtain ⟨x,m⟩ := b₀.nonempty
    obtain ⟨p,_,rfl⟩ := (w _).mp (b₀.valid _ m)
    exact ⟨p,m⟩
  · intro p q hp hq l
    have v := weak o pr i c h (inQ _ hp) hq l
    exact b₀.weaker _ hp _ ⟨b₀.valid _ hp,(w _).mpr ⟨q,v,rfl⟩,(e.graph _ _ _).mpr l⟩
  · intro p q hp hq
    obtain ⟨x,m,l,r⟩ := b₀.directed _ hp _ hq
    obtain ⟨x,_,rfl⟩ := (w _).mp (b₀.valid _ m)
    exact ⟨x,m,(e.graph _ _ _).mp l.2.2,(e.graph _ _ _).mp r.2.2⟩
  intro D d
  obtain ⟨B,j⟩ := W.cut U₀ (W.env (e.j D)) (fun s => W.mem (s 0) (s 1)) (by int16410)
  change ∀ x, W.mem x B ↔ W.mem x U₀ ∧ W.mem x (e.j D) at j
  have dense : DenseOn W U₀ (e.j L) B := by
    refine ⟨fun x k => ((j x).mp k).1,?_⟩
    intro x m
    obtain ⟨q,v,rfl⟩ := (w _).mp m
    obtain ⟨t,t₀,t₁,t₂⟩ := hits o pr i c h v d
    exact ⟨_,(j _).mpr ⟨(w _).mpr ⟨t,t₀,rfl⟩,(e.mem _ _).mpr t₂⟩,(e.graph _ _ _).mpr t₁⟩
  obtain ⟨x,k,l⟩ := ((meeting_iff _).mp b₀).meets B dense
  obtain ⟨p,_,rfl⟩ := (w _).mp (b₀.valid _ l)
  exact ⟨p,(e.mem _ _).mp ((j _).mp k).2,l⟩

end IU13B1.Tail

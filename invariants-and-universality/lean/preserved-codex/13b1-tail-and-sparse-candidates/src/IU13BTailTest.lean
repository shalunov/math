import IU13BTailGeneric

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

/-- A ground class of extensions which refines every actual initial condition
has a representative whose initial segment lies in the fixed filter. -/
theorem meet_below (sub : V.sub D P)
    (r : ∀ q ∈ Z, ∃ x, V.mem x D ∧ V.atPair L x q) :
    ∃ p, Viable V P a Z p ∧ V.mem p D := by
  obtain ⟨Y,b⟩ := V.cut Q (push D (V.env a))
    (fun s => ∃ t, V.mem t (s 1) ∧ Bank13B2.Prefix V t (s 2) (s 0))
    (by unfold Bank13B2.Prefix; int16410)
  change ∀ y, V.mem y Y ↔ V.mem y Q ∧ ∃ t, V.mem t D ∧ Bank13B2.Prefix V t a y at b
  obtain ⟨x,v,hx|miss⟩ := h.ground Y
  · obtain ⟨_,t,e,f⟩ := (b _).mp hx
    exact ⟨t,⟨sub _ e,x,v,f⟩,e⟩
  obtain ⟨t,m,l⟩ := r x v
  obtain ⟨z,j⟩ := prefix_exists V t a
  obtain ⟨e,k⟩ := (c _).mp (h.valid _ v)
  obtain ⟨z₀,_,b',_⟩ := pr.restrict _ i _ _ (sub _ m) j
  have z₁ := (c _).mpr ⟨z₀,prefix_early j⟩
  exact (miss z ⟨z₁,h.valid _ v,b' _ e k l⟩ ((b _).mpr ⟨z₁,t,m,j⟩)).elim

theorem hits (vp : Viable V P a Z p) (d : DenseOn V P L D) :
    ∃ t, Viable V P a Z t ∧ V.atPair L t p ∧ V.mem t D := by
  obtain ⟨B,b⟩ := V.cut D (push L (V.env p)) (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
  change ∀ x, V.mem x B ↔ V.mem x D ∧ V.atPair L x p at b
  have k : V.sub B P := fun _ j => d.1 _ ((b _).mp j).1
  have r (q) (j : q ∈ Z) : ∃ x, V.mem x B ∧ V.atPair L x q := by
    obtain ⟨t,l,u,v⟩ := amalgamate o pr i c h _ vp _ j
    obtain ⟨x,x₀,x₁⟩ := d.2 _ l
    exact ⟨x,(b _).mpr ⟨x₀,o.transitive _ _ _ (d.1 _ x₀) l vp.1 x₁ u⟩,
      o.transitive _ _ _ (d.1 _ x₀) l ((c _).mp (h.valid _ j)).1 x₁ v⟩
  obtain ⟨t,v,e⟩ := meet_below o pr i c h k r
  exact ⟨t,v,((b _).mp e).2,((b _).mp e).1⟩

end IU13B1.Tail

import IU11122NormalizedRestriction

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b μ S c η Z h f F A B T N' D E R H K u v w x y z g n : V.obj}

/-- Universal nullity in the original model on the given Borel space.
The strict test uses every nonzero positive lower cut ε. -/
def UniversallyNullOn (V : ZFCModel.{0}) (S c Z : V.obj) :=
  ∀ h, Probability V.toSets S c h → Atomless V.toSets S h →
    ∀ ε, Cut V.toSets ε → ε ≠ V.empty →
      ∃ H, V.mem H c ∧ V.sub Z H ∧ IU11121.LT V.toSets (V.app h H) ε

/-- The price is read at the actual graph h. For nonzero m the witness
e is exactly the lower cut of the ratio with numerator one and denominator m. -/
def ReciprocalCover (V : ZFCModel.{0}) (Z h zero one m H : V.obj) :=
  V.sub Z H ∧ ∃ t, V.atPair h H t ∧ (m ≠ zero →
    ∃ e, (∀ q, V.mem q e ↔ Low V one m q) ∧ V.sub t e ∧ t ≠ e)

theorem dReciprocalCover (V : ZFCModel.{0}) (Z h zeroIdx one m H : Nat) :
    V.D (fun s => ReciprocalCover V (s Z) (s h) (s zeroIdx) (s one) (s m) (s H)) := by
  unfold ReciprocalCover
  repeat' first | apply dLow | apply D.atPair | apply D.atom | apply D.equal
                | apply D.both | apply D.iff | apply D.neg | apply D.imp
                | apply D.some | apply D.every

/-- A single graph of covers. Row zero can be the whole space. -/
theorem reciprocal_covers (sub : V.sub Z S) (null : UniversallyNullOn V S c Z)
    (pr : Probability V.toSets S c h) (atom : Atomless V.toSets S h) :
    ∃ F, V.Map F V.omega c ∧ (∀ n, V.mem n V.omega → V.sub Z (V.app F n)) ∧
      ∀ m : N V, 0 < m → ∃ e, Weight 1 m e ∧ IU11121.LT V.toSets (V.app h (V.app F m.val)) e := by
  obtain ⟨_,mh⟩ := pr.2.1
  obtain ⟨r,rel⟩ := V.relate V.omega c (push Z (push h (push V.empty (V.env V.one))))
    (fun s => ReciprocalCover V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (dReciprocalCover V 5 6 7 8 0 1)
  change V.Rel V.omega c r (ReciprocalCover V Z h V.empty V.one) at rel
  obtain ⟨F,mF,rows⟩ := select rel (by
    intro n mn
    by_cases eq : n = V.empty
    · exact ⟨_,pr.1.2.1,sub,_,(mh.2 _ pr.1.2.1).2,fun ne => (ne eq).elim⟩
    let m : N V := ⟨n,mn⟩
    have pos : 0 < m := N.pos.mpr eq
    obtain ⟨e,we⟩ := low_set 1 m
    obtain ⟨H,mH,le,lt⟩ := null h pr atom _ (weight_cut pos we) (weight_pos N.one_pos pos we)
    exact ⟨H,mH,le,_,(mh.2 _ mH).2,fun _ => ⟨e,we,lt⟩⟩)
  refine ⟨F,mF,fun n mn => (rows n mn).1,?_⟩
  intro m pos
  obtain ⟨t,ht,row⟩ := (rows _ m.num).2
  rw [map_at mh ht]
  exact row (N.pos.mp pos)

end
end IU11122

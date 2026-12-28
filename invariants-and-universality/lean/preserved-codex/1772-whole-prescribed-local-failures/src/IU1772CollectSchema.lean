import IU1772CollectForcing
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Collect
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}


/-- The usual first-order Collection schema, with assignments in the model.
Only equality and membership occur in the syntax.  No name predicate is added. -/
def CollectionZF (N : ZFSet.{u}) :=
  ∀ (φ : Sentence) (v : Nat → ZFSet.{u}), Params N v → ∀ a ∈ N,
    (∀ x ∈ a, ∃ y ∈ N, Holds N (push y (push x v)) φ) →
    ∃ b ∈ N, ∀ x ∈ a, ∃ y ∈ b, Holds N (push y (push x v)) φ

theorem collect_partial (W : Space N) (h : CollectionZF N)
    {v : Nat → ZFSet.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop} (hv : Params N v)
    (t : Test (root N v).more (fun w => r w.2 w.1)) (am : a ∈ N) :
    ∃ b ∈ N, ∀ x ∈ a, (∃ y ∈ N, r x y) → ∃ y ∈ b, r x y := by
  obtain ⟨d,dm,k⟩ := select W am hv t.ex
  have all (x) (xd : x ∈ d) : ∃ y ∈ N, Holds N (push y (push x v)) t.code := by
    obtain ⟨xa,y,ym,xy⟩ := (k _).mp xd
    exact ⟨y,ym,(t.sound (y,x) ⟨ym,W.down am xa⟩).mpr xy⟩
  obtain ⟨b,bm,q⟩ := h _ v hv _ dm all
  refine ⟨b,bm,?_⟩
  intro x xa l
  obtain ⟨y,yb,f⟩ := q x ((k x).mpr ⟨xa,l⟩)
  exact ⟨y,yb,(t.sound (y,x) ⟨W.down bm yb,W.down am xa⟩).mp f⟩

theorem collect_forcing (B : GroundZF M) (h : CollectionZF M)
    (φ : Sentence) {v : Nat → ZFSet.{u}} (hv : Names P v) (xm : X ∈ M) :
    ∃ b ∈ M, ∀ τ ∈ X, ∀ p : P.Conditions,
      (∃ σ ∈ M, HereditaryName P σ ∧ Force P p (push σ (push τ v)) φ) →
      ∃ σ ∈ b, HereditaryName P σ ∧ Force P p (push σ (push τ v)) φ := by
  have W := ground_space P B
  have m : Params M v := fun i => (hv i).1
  have u := (m.cons P.carrier_mem).cons P.order_mem
  have d : Test (root M (push P.orderCode (push P.carrier v))).more
      (fun w => Request M P.carrier P.orderCode v φ w.2 w.1) :=
    requestTest W φ (parameter u 1).up (parameter u 0).up (v := fun _ => v)
      (fun i => (parameter u (i+2)).up) input.up Slot.new
  obtain ⟨b,bm,l⟩ := collect_partial W h u (r := Request M P.carrier P.orderCode v φ)
    d (W.prod xm P.carrier_mem)
  refine ⟨b,bm,?_⟩
  rintro τ k p ⟨σ,sm,hn,r⟩
  obtain ⟨ρ,rb,e⟩ := l _ (pair_mem_prod.mpr ⟨k,p.property⟩) ⟨σ,sm,τ,W.down xm k,p.val,
    W.down P.carrier_mem p.property,rfl,(certified P B sm).mpr hn,r⟩
  obtain ⟨_,_,c,f⟩ := split_iff.mp e
  exact ⟨ρ,rb,(certified P B (W.down bm rb)).mp c,f⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Collect
end

import IU1772ResolveOldClubs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

def Picks (C O F Y i p : ZFSet.{u}) :=
  (∃ y ∈ Y, Hit C O F (pair i y) p) ∨ ∀ y ∈ Y, Neg C O F (pair i y) p

section
variable {A : Type (u+1)} {c : Env M A}
    {u₁ u₂ u₃ u₄ u₅ u₆ : A → ZFSet.{u}} (W : Space M)
include W

def bitTest (hc : Slot c u₁) (ho : Slot c u₂) (hf : Slot c u₃) (hi : Slot c u₄)
    (hy : Slot c u₅) (hp : Slot c u₆) :
    Test c (fun v => Hit (u₁ v) (u₂ v) (u₃ v) (pair (u₄ v) (u₅ v)) (u₆ v)) :=
  Test.someIn W hc ((Test.edge W hp.up Slot.new ho.up).and
    (doubleEdge W hi.up hy.up Slot.new hf.up))

def pickTest (hc : Slot c u₁) (ho : Slot c u₂) (hf : Slot c u₃) (hy : Slot c u₄)
    (hi : Slot c u₅) (hp : Slot c u₆) :
    Test c (fun v => Picks (u₁ v) (u₂ v) (u₃ v) (u₄ v) (u₅ v) (u₆ v)) :=
  (Test.someIn W hy (bitTest W hc.up ho.up hf.up hi.up Slot.new hp.up)).or
    (Test.every W hy (noTest W hc.up ho.up hp.up
      (fun w => Hit (u₁ w.2) (u₂ w.2) (u₃ w.2) (pair (u₅ w.2) w.1))
      (bitTest W hc.up.up ho.up.up hf.up.up hi.up.up Slot.new.up Slot.new)))
end

theorem generic_choices (W : Space M) (hn : n ∈ M) (o : OrdinalSet n)
    (idx : Indexed M P.carrier) (closed : ClosedAt P n)
    {G : Set P.Conditions} (gen : Generic P G) (hi : I ∈ n) (hy : Y ∈ M) (hf : F ∈ M) :
    ∃ q ∈ G, ∀ i ∈ I, Picks P.carrier P.orderCode F Y i q.val := by
  have im := W.down hn hi
  have v := (((two P.carrier_mem P.order_mem).cons hf).cons hy).cons im
  let R := pairSep (Picks P.carrier P.orderCode F Y) I P.carrier
  have rm : R ∈ M := relation W im P.carrier_mem v _
    (pickTest W (parameter v 3).up.up (parameter v 4).up.up (parameter v 2).up.up
      (parameter v 1).up.up Slot.new.up Slot.new)
  have step : DenseList P I R := by
    intro i l p
    by_cases b : ∃ q : P.Conditions, P.le q p ∧ ∃ y ∈ Y, Hit P.carrier P.orderCode F (pair i y) q.val
    · obtain ⟨q,k,r⟩ := b
      exact ⟨q,k,rel_pair.mpr ⟨l,q.property,.inl r⟩⟩
    exact ⟨p,P.refl p,rel_pair.mpr ⟨l,p.property,
      .inr (fun y m q u k h => b ⟨⟨_,u⟩,k,y,m,h⟩)⟩⟩
  obtain ⟨A,am,read⟩ := select W P.carrier_mem v
    (Test.every W (parameter v 0)
      (pickTest W (parameter v 3).up (parameter v 4).up (parameter v 2).up
        (parameter v 1).up Slot.new input.up))
  have dense (p : P.Conditions) : ∃ q, P.le q p ∧ q.val ∈ A := by
    obtain ⟨_,_,_,q,l,r⟩ := meet_list W hn o idx closed hi rm step p
    refine ⟨q,l,(read _).mpr ⟨q.property,?_⟩⟩
    intro i k
    obtain ⟨s,_,b,c⟩ := r i k
    rcases (rel_pair.mp b).2.2 with ⟨y,m,h⟩|h
    · exact .inl ⟨_,m,hit_mono c h⟩
    exact .inr (fun y m => no_mono c (h _ m))
  obtain ⟨q,k,r⟩ := gen.meets am (fun _ m => ((read _).mp m).1) dense
  exact ⟨q,k,((read _).mp r).2⟩

def NoShort (M N n : ZFSet.{u}) :=
  ∀ I ∈ n, ∀ Y ∈ M, ∀ f ∈ N, IsFunc I Y f → f ∈ M

theorem no_short (B : GroundZF M) (hn : n ∈ M) (o : OrdinalSet n)
    (idx : Indexed M P.carrier) (closed : ClosedAt P n)
    {G : Set P.Conditions} (gen : Generic P G) : NoShort M (extension P G) n := by
  have W := ground_space P B
  intro I hi Y hy f fm fn
  have im := W.down hn hi
  obtain ⟨F,hf,_,read⟩ := reading P B gen (W.prod im hy) fm
  obtain ⟨q,gq,all⟩ := generic_choices W hn o idx closed gen hi hy hf
  have v := ((two P.carrier_mem P.order_mem).cons hf).cons (W.down P.carrier_mem q.property)
  let R := pairSep (fun i y => Hit P.carrier P.orderCode F (pair i y) q.val) I Y
  have rm : R ∈ M := relation W im hy v _ (bitTest W (parameter v 2).up.up
    (parameter v 3).up.up (parameter v 1).up.up Slot.new.up Slot.new (parameter v 0).up.up)
  have eq : R = f := by
    apply ZFSet.ext
    intro x
    constructor
    · intro k
      obtain ⟨i,l,y,m,rfl,h⟩ := mem_pairSep.mp k
      exact (read _ (pair_mem_prod.mpr ⟨l,m⟩)).mpr ((hit_read gen).mp ⟨_,gq,h⟩)
    intro k
    obtain ⟨i,l,y,m,rfl⟩ := mem_prod.mp (fn.1 k)
    rcases all i l with ⟨z,u,h⟩|bad
    · have fz := (read _ (pair_mem_prod.mpr ⟨l,u⟩)).mpr ((hit_read gen).mp ⟨_,gq,h⟩)
      rw [(fn.2 _ l).unique k fz]
      exact rel_pair.mpr ⟨l,u,h⟩
    obtain ⟨p,gp,b⟩ := (read _ (pair_mem_prod.mpr ⟨l,m⟩)).mp k
    obtain ⟨r,_,rq,rp⟩ := gen.directed gq gp
    exact (bad _ m _ r.property rq ⟨_,p.property,rp,b⟩).elim
  exact eq ▸ rm

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end

import IU1772PrefixPast
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W

def relationTest (hx : Slot ctx x) (hy : Slot ctx y) (hr : Slot ctx r)
    (φ : α → ZFSet.{u} → ZFSet.{u} → Prop)
    (test : Test ctx.more.more (fun w => φ w.2.2 w.2.1 w.1)) :
    Test ctx (fun v => r v = pairSep (φ v) (x v) (y v)) := by
  apply ((Test.every W hr (Test.prod W hx.up hy.up Slot.new)).and
    (Test.every W hx (Test.every W hy.up
      ((Test.edge W Slot.new.up Slot.new hr.up.up).iff test)))).iff_of
  intro v _
  dsimp only
  constructor
  · rintro ⟨s,k⟩
    apply ZFSet.ext
    intro z
    constructor
    · intro m
      obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod.mp (s _ m)
      exact rel_pair.mpr ⟨hp,hq,(k _ hp _ hq).mp m⟩
    · intro m
      obtain ⟨p,hp,q,hq,rfl,b⟩ := mem_pairSep.mp m
      exact (k _ hp _ hq).mpr b
  · intro e
    rw [e]
    exact ⟨fun _ m => rel_sub m,fun _ h _ k =>
      rel_pair.trans ((and_iff_right h).trans (and_iff_right k))⟩

def orderTest (ho : Slot ctx o) (hc : Slot ctx c) (hr : Slot ctx r) :
    Test ctx (fun v => r v = pairSep (StepLe M (o v)) (c v) (c v)) :=
  relationTest W hc hc hr (fun v => StepLe M (o v))
    (cmpTest W Slot.new.up Slot.new
      (fun v a f b g => pair a b ∈ o v.2.2 ∧ g ⊆ f)
      ((Test.edge W Slot.new.up.up.up Slot.new.up ho.up.up.up.up.up.up).and
        (subTest W Slot.new Slot.new.up.up)))

def requestedTest (hx : Slot ctx x) (hc : Slot ctx c) (hk : Slot ctx k) (hr : Slot ctx r) :
    Test ctx (fun v => r v = pairSep
      (fun a p => split M a fun z w => RawBit (k v) z w p) (x v) (c v)) :=
  relationTest W hx hc hr (fun v a p => split M a fun z w => RawBit (k v) z w p)
    (splitTest W Slot.new.up (fun v z w => RawBit (k v.2.2) z w v.1)
      ((Test.eq Slot.new.up Slot.new).or
        (((Test.mem Slot.new.up Slot.new).and
          (doubleEdge W Slot.new.up Slot.new Slot.new.up.up hk.up.up.up.up)).or
          ((Test.mem Slot.new Slot.new.up).and
            (doubleEdge W Slot.new Slot.new.up Slot.new.up.up hk.up.up.up.up)))))

def pullTest (hx : Slot ctx x) (hc : Slot ctx c) (hk : Slot ctx k) (hr : Slot ctx r) :
    Test ctx (fun v => r v = pull M (x v) (c v) (k v)) :=
  relationTest W hx hc hr (fun v a p => split M p fun b _ => pair a b ∈ k v)
    (splitTest W (ctx := ctx.more.more) Slot.new (fun z b _ => pair z.2.1 b ∈ k z.2.2)
      (Test.edge W Slot.new.up.up.up Slot.new.up hk.up.up.up.up))
end

theorem order_mem (W : Space M) (cm : C ∈ M) (om : O ∈ M) :
    pairSep (StepLe M O) C C ∈ M := by
  have v := two om cm
  exact relation W cm cm v _ (cmpTest W Slot.new.up Slot.new
    (fun _ a f b g => pair a b ∈ O ∧ g ⊆ f)
    ((Test.edge W Slot.new.up.up.up Slot.new.up (parameter v 0).up.up.up.up.up.up).and
      (subTest W Slot.new Slot.new.up.up)))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
end

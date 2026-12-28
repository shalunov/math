import IU1772ThinClosure
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


def OptionAt (C O F i y p : ZFSet.{u}) :=
  Hit C O F (pair i y) p ∧ ∀ z ∈ y, Neg C O F (pair i z) p

def Alternatives (P : InternalForcing M) (t F : ZFSet.{u}) :=
  pairSep (fun i y => ∃ p ∈ P.carrier, OptionAt P.carrier P.orderCode F i y p) t t

def Separate (P : InternalForcing M) (t A : ZFSet.{u}) :=
  ∀ x ∈ t, ∀ y ∈ t, ∀ p q r : P.Conditions, pair x p.val ∈ A → pair y q.val ∈ A →
    P.le r p → P.le r q → x = y

def BoundedChoices (P : InternalForcing M) (t : ZFSet.{u}) :=
  ∀ A ∈ M, Separate P t A → ∃ k ∈ t, ∀ x ∈ t, ∀ p : P.Conditions, pair x p.val ∈ A → x ∈ k

section
variable {α : Type (u+1)} {c : Env M α} {a b d l h r : α → ZFSet.{u}} (W : Space M)
include W
def optionTest (hc : Slot c a) (ho : Slot c b) (hf : Slot c d) (hi : Slot c l)
    (hy : Slot c h) (hp : Slot c r) :
    Test c (fun v => OptionAt (a v) (b v) (d v) (l v) (h v) (r v)) :=
  (bitTest W hc ho hf hi hy hp).and
    (Test.every W hy (noTest W hc.up ho.up hp.up
      (fun w => Hit (a w.2) (b w.2) (d w.2) (pair (l w.2) w.1))
      (bitTest W hc.up.up ho.up.up hf.up.up hi.up.up Slot.new.up Slot.new)))
end

theorem options_mem (W : Space M) (P : InternalForcing M) (ht : t ∈ M) (fm : F ∈ M) :
    Alternatives P t F ∈ M := by
  have v := (two P.carrier_mem P.order_mem).cons fm
  exact relation W ht ht v _ (Test.someIn W (parameter v 1).up.up
    (optionTest W (parameter v 1).up.up.up (parameter v 2).up.up.up (parameter v 0).up.up.up
      Slot.new.up.up Slot.new.up Slot.new))

theorem options_bound (W : Space M) (ht : t ∈ M) (o : OrdinalSet t) (cc : BoundedChoices P t)
    (fm : F ∈ M) : Bounded t (Alternatives P t F) := by
  intro i k
  have v := ((two P.carrier_mem P.order_mem).cons fm).cons (W.down ht k)
  let R := pairSep (OptionAt P.carrier P.orderCode F i) t P.carrier
  have rm : R ∈ M := relation W ht P.carrier_mem v _
    (optionTest W (parameter v 2).up.up (parameter v 3).up.up (parameter v 1).up.up
      (parameter v 0).up.up Slot.new.up Slot.new)
  have sp : Separate P t R := by
    intro x hx y hy p q r rp rq l h
    obtain ⟨_,_,px,no⟩ := rel_pair.mp rp
    obtain ⟨_,_,qy,ne⟩ := rel_pair.mp rq
    rcases o.2.2 _ hx _ hy with e|e|e
    · exact (ne _ e _ r.property h (hit_mono l px)).elim
    · exact e
    exact (no _ e _ r.property l (hit_mono h qy)).elim
  obtain ⟨b,bt,w⟩ := cc R rm sp
  refine ⟨b,bt,?_⟩
  intro y yt m
  obtain ⟨_,_,p,u,a⟩ := rel_pair.mp m
  exact w y yt ⟨_,u⟩ (rel_pair.mpr ⟨yt,u,a⟩)

theorem capture (W : Space M) (ht : t ∈ M) (o : OrdinalSet t) (fm : F ∈ M)
    {G : Set P.Conditions} (gen : Generic P G) (hi : i ∈ t)
    (ex : ∃ y ∈ t, ∃ p ∈ G, pair (pair i y) p.val ∈ F) :
    ∃ y ∈ t, pair i y ∈ Alternatives P t F ∧ ∃ p ∈ G, pair (pair i y) p.val ∈ F := by
  have v := (((two P.carrier_mem P.order_mem).cons fm).cons (W.down ht hi)).cons ht
  let A := ZFSet.sep (fun p => ∃ y ∈ t, OptionAt P.carrier P.orderCode F i y p) P.carrier
  have am : A ∈ M := sep_mem W P.carrier_mem v _
    (Test.someIn W (parameter v 0) (optionTest W (parameter v 3).up (parameter v 4).up
      (parameter v 2).up (parameter v 1).up Slot.new input.up))
  obtain ⟨p,gp,l⟩ := meet_or_avoid W gen am
  rcases l with yes|no
  · obtain ⟨_,y,yt,a⟩ := mem_sep.mp yes
    exact ⟨_,yt,rel_pair.mpr ⟨hi,yt,_,p.property,a⟩,(hit_read gen).mp ⟨_,gp,a.1⟩⟩
  obtain ⟨y,yt,q,gq,k⟩ := ex
  obtain ⟨r,_,rp,rq⟩ := gen.directed gp gq
  obtain ⟨x,⟨xt,⟨s,sp,h⟩,least⟩,_⟩ := o.least
    (d := fun z => ∃ s : P.Conditions, P.le s p ∧ Hit P.carrier P.orderCode F (pair i z) s.val)
    ⟨y,yt,r,rp,_,q.property,rq,k⟩
  apply (no _ sp ?_).elim
  exact mem_sep.mpr ⟨s.property,x,xt,h,fun z zx a m l e =>
    least z zx ⟨⟨_,m⟩,P.trans (p := ⟨_,m⟩) l sp,e⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end

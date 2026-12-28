import IU1772ThinSeen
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


def MatchAt (e B L k i j : ZFSet.{u}) : Prop :=
  ∀ x ∈ collect e k B, (pair i x ∈ B ↔ pair j x ∈ B) ∧
    ∀ y ∈ k, (pair i (pair x y) ∈ L ↔ pair j (pair x y) ∈ L)

theorem mates (m : MatchAt e A L k i j) (p : MatchAt e A L k i l) : MatchAt e A L k j l :=
  fun x h => ⟨(m x h).1.symm.trans (p x h).1,fun y w =>
    ((m x h).2 y w).symm.trans ((p x h).2 y w)⟩

def pioneers (t e B L : ZFSet.{u}) := pairSep
  (fun k i => ∀ j ∈ i, ¬MatchAt e B L k i j) t t

section
variable {α : Type (u+1)} {ctx : Env M α} {E B L k i j : α → ZFSet.{u}} (W : Space M)
include W
def matchTest (he : Slot ctx E) (hb : Slot ctx B) (hl : Slot ctx L)
    (hk : Slot ctx k) (hi : Slot ctx i) (hj : Slot ctx j) :
    Test ctx (fun v => MatchAt (E v) (B v) (L v) (k v) (i v) (j v)) := by
  apply (Test.every W he
    ((Test.someIn W hk.up (Test.edge W Slot.new Slot.new.up hb.up.up)).imp
      (((Test.edge W hi.up Slot.new hb.up).iff (Test.edge W hj.up Slot.new hb.up)).and
        (Test.every W hk.up ((markTest W hi.up.up Slot.new.up Slot.new hl.up.up).iff
          (markTest W hj.up.up Slot.new.up Slot.new hl.up.up)))))).iff_of
  intro v _
  exact ⟨fun m x h => m _ (collect_iff.mp h).1 (collect_iff.mp h).2,
    fun m x l s => m _ (collect_iff.mpr ⟨l,s⟩)⟩
end

theorem pioneers_mem (W : Space N) (tm : t ∈ N) (em : e ∈ N) (bm : A ∈ N)
    (lm : L ∈ N) : pioneers t e A L ∈ N := by
  have v := (two bm lm).cons em
  exact relation W tm tm v _ (Test.every W Slot.new
    (matchTest W (parameter v 0).up.up.up (parameter v 1).up.up.up
      (parameter v 2).up.up.up Slot.new.up.up Slot.new.up Slot.new).not)

theorem repeat_at (ot : OrdinalSet t) (zt : z ∈ t)
    (cl : Reflects t (pioneers t e A L) z) (kz : k ∈ z) :
    ∃ j ∈ z, MatchAt e A L k z j := by
  have ne : ∃ j ∈ t, MatchAt e A L k z j :=
    ⟨_,zt,fun _ _ => ⟨Iff.rfl,fun _ _ => Iff.rfl⟩⟩
  obtain ⟨j,⟨jt,m,f⟩,_⟩ := ot.least ne
  exact ⟨j,cl _ kz _ jt (rel_pair.mpr ⟨ot.1 _ zt _ kz,jt,
    fun _ l g => f _ l (mates (mates m (fun _ _ =>
      ⟨Iff.rfl,fun _ _ => Iff.rfl⟩)) g)⟩),m⟩

def describe (N A L k U i d : ZFSet.{u}) := split N d (fun a f =>
    ∀ x ∈ U, (x ∈ a ↔ pair i x ∈ A) ∧
      ∀ y ∈ k, (pair x y ∈ f ↔ pair i (pair x y) ∈ L))

theorem describe_mem (W : Space N) (im : I ∈ N) (hm : H ∈ N) (am : A ∈ N)
    (lm : L ∈ N) (km : k ∈ N) (um : U ∈ N) :
    pairSep (describe N A L k U) I H ∈ N := by
  have v := ((two am lm).cons km).cons um
  apply relation W im hm v
  unfold describe
  apply splitTest W Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × _) a f => ∀ x ∈ U, (x ∈ a ↔ pair w.2.1 x ∈ A) ∧
      ∀ y ∈ k, (pair x y ∈ f ↔ pair w.2.1 (pair x y) ∈ L))
  exact Test.every W (parameter v 0).up.up.up.up
    (((Test.mem Slot.new Slot.new.up.up).iff
      (Test.edge W Slot.new.up.up.up.up Slot.new (parameter v 2).up.up.up.up.up)).and
       (Test.every W (parameter v 1).up.up.up.up.up
         ((Test.edge W Slot.new.up Slot.new Slot.new.up.up).iff
          (markTest W Slot.new.up.up.up.up.up Slot.new.up Slot.new
            (parameter v 3).up.up.up.up.up.up))))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end

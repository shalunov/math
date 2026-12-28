import IU1772UniformPush
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
open IUActualGroundForcing ZFSet Thin Spines Hulls
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S B Z₀ Q Γ Ξ Ω Δ : ZFSet.{u}}


def ins (l x y : ZFSet.{u}) := pair l (pair x y)
def tape (O : ZFSet.{u}) := prod O (prod O O)
def Good (i l x y : ZFSet.{u}) :=
  l = num 0 ∨ l = num 1 ∨ (l = num 2 ∧ x ∈ i ∧ y ∈ i) ∨
  (l = num 3 ∧ x ∈ i) ∨ (l = num 4 ∧ x ∈ i)
def Line (O F i : ZFSet.{u}) :=
  ∃ l ∈ O, ∃ x ∈ O, ∃ y ∈ O, pair i (ins l x y) ∈ F ∧ Good i l x y
def Prefix (O d F : ZFSet.{u}) :=
  IsFunc d (tape O) F ∧ ∀ i ∈ d, Line O F i
def Scripts (N O C : ZFSet.{u}) :=
  C ∈ N ∧ ∀ k F, pair k F ∈ C ↔
    k ∈ O ∧ F ∈ N ∧ ∃ d ∈ O, Step k d ∧ Prefix O d F

section
variable {α : Type (u+1)} {ctx : Env N α} {a b f g i j : α → ZFSet.{u}}
def labels (ctx : Env N α) := (m : Nat) → Slot ctx (fun _ => num m)
def labels.up (r : labels ctx) : labels ctx.more := fun m => (r m).up

def goodTest (r : labels ctx) (hi : Slot ctx i) (hl : Slot ctx j) (hx : Slot ctx a) (hy : Slot ctx b) :
    Test ctx (fun v => Good (i v) (j v) (a v) (b v)) :=
  (Test.eq hl (r 0)).or ((Test.eq hl (r 1)).or
    (((Test.eq hl (r 2)).and ((Test.mem hx hi).and (Test.mem hy hi))).or
      (((Test.eq hl (r 3)).and (Test.mem hx hi)).or
       ((Test.eq hl (r 4)).and (Test.mem hx hi)))))

variable (W : Space N)
include W

def instTest (hf : Slot ctx f) (hi : Slot ctx i) (hl : Slot ctx j)
    (hx : Slot ctx a) (hy : Slot ctx b) :
    Test ctx (fun v => pair (i v) (ins (j v) (a v) (b v)) ∈ f v) := by
  apply ((Test.pairIs W hx.up hy.up Slot.new).and
    (markTest W hi.up hl.up Slot.new hf.up)).ex.iff_of
  intro v h
  exact ⟨fun ⟨z,_,e,l⟩ => by dsimp only at e l; subst z; exact l,
    fun p => ⟨_,W.pairing (hx.inside h) (hy.inside h),rfl,p⟩⟩

def lineTest (r : labels ctx) (ho : Slot ctx g) (hf : Slot ctx f) (hi : Slot ctx i) :
    Test ctx (fun v => Line (g v) (f v) (i v)) :=
  Test.someIn W ho (Test.someIn W ho.up (Test.someIn W ho.up.up
    ((instTest W hf.up.up.up hi.up.up.up Slot.new.up.up Slot.new.up Slot.new).and
      (goodTest r.up.up.up hi.up.up.up Slot.new.up.up Slot.new.up Slot.new))))

def prefixTest (r : labels ctx) (ho : Slot ctx g) (ht : Slot ctx (fun v => tape (g v)))
    (hd : Slot ctx j) (hf : Slot ctx f) :
    Test ctx (fun v => Prefix (g v) (j v) (f v)) :=
  (Test.func W hd ht hf).and (Test.every W hd (lineTest W r.up ho.up hf.up Slot.new))
end

theorem scripts (W : Space N) (o : Digits O) (om : O ∈ N) :
    ∃ C, Scripts N O C ∧ ∀ z ∈ C, ∃ k F, z = pair k F := by
  have tm : tape O ∈ N := W.prod om (W.prod om om)
  obtain ⟨Y,m,q⟩ := W.power (W.prod om tm)
  have p : Params N num := fun j => W.down om (o.mem j)
  have v := (p.cons tm).cons om
  let C := pairSep (fun k F => ∃ d ∈ O, Step k d ∧ Prefix O d F) O Y
  have r : labels (root N (push O (push (tape O) num))) := fun i => parameter v (i+2)
  have cm : C ∈ N := relation W om m v _
    (Test.someIn W (parameter v 0).up.up
      ((Test.Step W Slot.new.up.up Slot.new).and
        (prefixTest W r.up.up.up (parameter v 0).up.up.up (parameter v 1).up.up.up
          Slot.new Slot.new.up)))
  refine ⟨C,⟨cm,fun k F => rel_pair.trans ⟨fun ⟨l,u,t⟩ => ⟨l,((q _).mp u).1,t⟩,?_⟩⟩,?_⟩
  · rintro ⟨k,h,d,x,l,b⟩
    refine ⟨k,(q _).mpr ⟨h,?_⟩,d,x,l,b⟩
    intro p z
    obtain ⟨i,e,y,j,rfl⟩ := mem_prod.mp (b.1.1 z)
    exact pair_mem_prod.mpr ⟨o.1.1 _ x _ e,j⟩
  intro p h
  obtain ⟨k,l,f,r,rfl⟩ := mem_prod.mp (rel_sub h)
  exact ⟨k,f,rfl⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
end

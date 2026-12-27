import IU1772ResolveDense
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

/-! The injection supplied by SmallIn assigns a slot to each old
signed entry. Unused slots and outside tags require no decision. -/

def Scheduled (t j g B i y w : ZFSet.{u}) :=
  y ∈ t ∧ w ∈ t ∧ pair j (image y w) ∈ g ∧ pair (pair j (image y w)) i ∈ B

def Tasks (C O F t j x g B I : ZFSet.{u}) :=
  pairSep (fun i p => ∀ y ∈ t, ∀ w ∈ t, pair j (image y w) ∈ g →
    pair (pair j (image y w)) i ∈ B → Decided C O F (pair x y) p) I C

section
variable {A : Type (u+1)} {ctx : Env M A} {s l m d h : A → ZFSet.{u}} (W : Space M)
include W
def slotTest (hj : Slot ctx s) (hy : Slot ctx l) (hw : Slot ctx m)
    (hi : Slot ctx d) (hb : Slot ctx h) :
    Test ctx (fun v => pair (pair (s v) (image (l v) (m v))) (d v) ∈ h v) := by
  apply ((entryShape W hj.up hy.up hw.up Slot.new).and (Test.edge W Slot.new hi.up hb.up)).ex.iff_of
  intro v k
  exact ⟨fun ⟨z,_,e,r⟩ => by dsimp only at e r; subst z; exact r,
    fun r => ⟨_,W.pairing (hj.inside k) (W.pairing (hy.inside k) (hw.inside k)),rfl,r⟩⟩
end

theorem tasks_mem (W : Space M) (P : InternalForcing M) (hf : F ∈ M)
    (ht : t ∈ M) (hj : j ∈ M) (hx : x ∈ M) (hg : g ∈ M) (hb : B₀ ∈ M) (hi : I ∈ M) :
    Tasks P.carrier P.orderCode F t j x g B₀ I ∈ M := by
  have v := ((((((two hg hb).cons hx).cons hj).cons ht).cons hf).cons P.order_mem).cons P.carrier_mem
  exact relation W hi P.carrier_mem v _
    (Test.every W (parameter v 3).up.up (Test.every W (parameter v 3).up.up.up
      ((markTest W (parameter v 4).up.up.up.up Slot.new.up Slot.new (parameter v 6).up.up.up.up).imp
        ((slotTest W (parameter v 4).up.up.up.up Slot.new.up Slot.new Slot.new.up.up.up
          (parameter v 7).up.up.up.up).imp
          (decideTest W (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up
            (parameter v 2).up.up.up.up Slot.new.up.up (parameter v 5).up.up.up.up Slot.new.up)))))

theorem tasks_dense (P : InternalForcing M) (f t j x : ZFSet.{u}) (inj : Injects g I B₀) :
    DenseList P I (Tasks P.carrier P.orderCode f t j x g B₀ I) := by
  intro i hi p
  by_cases some : ∃ y w, Scheduled t j g B₀ i y w
  · obtain ⟨y,w,_,_,_,k⟩ := some
    obtain ⟨q,l,b⟩ := decide_one P p f (pair x y)
    refine ⟨q,l,rel_pair.mpr ⟨hi,q.property,?_⟩⟩
    intro a _ z _ _ e
    have eq := (pair_inj.mp (pair_inj.mp (inj.2 _ _ _ e k)).2).1
    rw [eq]
    exact b
  exact ⟨p,P.refl p,rel_pair.mpr ⟨hi,p.property,fun y a w b m k =>
    (some ⟨y,w,a,b,m,k⟩).elim⟩⟩

theorem decide_support (W : Space M) (hn : n ∈ M) (o : OrdinalSet n)
    (idx : Indexed M P.carrier) (closed : ClosedAt P n)
    (hf : F ∈ M) (ht : t ∈ M) (hj : j ∈ M) (hx : x ∈ t)
    (sg : g ∈ support M n t j) (p : P.Conditions) :
    ∃ q, P.le q p ∧ Decides P.carrier P.orderCode F t j x q.val g := by
  obtain ⟨_,gm,I,hi,_,B,bm,inj⟩ := short_iff.mp sg
  have m := tasks_mem W P hf ht hj (W.down ht hx) gm bm (W.down hn hi)
  obtain ⟨_,_,_,q,l,sol⟩ := meet_list W hn o idx closed hi m (tasks_dense P F t j x inj) p
  refine ⟨q,l,?_⟩
  intro y hy w hw e
  obtain ⟨i,k,_⟩ := inj.1.2 _ e
  obtain ⟨v,_,r,vq⟩ := sol i (pair_mem_prod.mp (inj.1.1 k)).2
  exact decided_mono vq ((rel_pair.mp r).2.2 y hy w hw e k)

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end

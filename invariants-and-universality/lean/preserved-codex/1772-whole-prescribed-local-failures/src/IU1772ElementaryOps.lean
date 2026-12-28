import IU1772ElementaryTruth
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Elementary
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def pairOp (U : ZFSet.{u}) := pairSep (fun p z => p = z) (prod U U) U
def addOp (N U : ZFSet.{u}) :=
  pairSep (fun p z => split N p fun x y => z = insert x y) (prod U U) U
def shiftOp (N O U A : ZFSet.{u}) :=
  pairSep (fun p z => split N p fun v x => Pushes O U v x z) (prod A U) A

def adjoinTest {α : Type (u+1)} {ctx : Env N α} {a b c : α → ZFSet.{u}}
    (W : Space N) (ha : Slot ctx a) (hb : Slot ctx b) (hc : Slot ctx c) :
    Test ctx (fun v => c v = insert (a v) (b v)) := by
  apply ((Test.mem ha hc).and ((subTest W hb hc).and
    (Test.every W hc ((Test.eq Slot.new ha.up).or (Test.mem Slot.new hb.up))))).iff_of
  intro v _
  dsimp only
  constructor
  · rintro ⟨m,s,l⟩
    exact ZFSet.ext fun _ => ⟨fun k => mem_insert_iff.mpr (l _ k),fun k =>
      (mem_insert_iff.mp k).elim (fun e => e.symm ▸ m) (fun d => s d)⟩
  intro h
  rw [h]
  exact ⟨mem_insert _ _,fun _ k => mem_insert_of_mem _ k,fun _ k => mem_insert_iff.mp k⟩

theorem pair_op (W : Space N) (um : U ∈ N) :
    pairOp U ∈ N ∧ Single (pairOp U) :=
  ⟨relation W (W.prod um um) um (two um um) _ (Test.eq Slot.new.up Slot.new),
    fun _ _ _ h k => (rel_pair.mp h).2.2.symm.trans (rel_pair.mp k).2.2⟩

theorem add_op (W : Space N) (um : U ∈ N) :
    addOp N U ∈ N ∧ Single (addOp N U) := by
  refine ⟨relation W (W.prod um um) um (two um um) _
    (splitTest W Slot.new.up (fun w x y => w.1 = insert x y)
      (adjoinTest W Slot.new.up Slot.new Slot.new.up.up)),?_⟩
  intro i y z h k
  obtain ⟨a,_,b,_,rfl⟩ := mem_prod.mp (rel_pair.mp h).1
  exact (split_iff.mp (rel_pair.mp h).2.2).2.2.trans (split_iff.mp (rel_pair.mp k).2.2).2.2.symm

theorem shift_op (W : Space N) (um : U ∈ N) (om : O ∈ N) (o : Digits O)
    (e : Envs N O U A) : shiftOp N O U A ∈ N ∧ Single (shiftOp N O U A) := by
  have v := (two om um).cons (W.down om (o.mem 0))
  refine ⟨relation W (W.prod e.1 um) e.1 v _
    (splitTest W Slot.new.up (fun w x y => Pushes O U x y w.1)
      (pushesTest W (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up
        (parameter v 2).up.up.up.up Slot.new.up Slot.new Slot.new.up.up)),?_⟩
  intro i y z h k
  obtain ⟨a,_,b,_,rfl⟩ := mem_prod.mp (rel_pair.mp h).1
  obtain ⟨_,ya,p⟩ := rel_pair.mp h
  obtain ⟨_,za,q⟩ := rel_pair.mp k
  exact ((push_iff e ya).mp (split_iff.mp p).2.2).trans
    ((push_iff e za).mp (split_iff.mp q).2.2).symm

end MixedBV.Ground.Relative.Native.Signed.Fusion.Elementary
end

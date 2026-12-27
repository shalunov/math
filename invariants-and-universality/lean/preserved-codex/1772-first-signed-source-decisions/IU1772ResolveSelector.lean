import IU1772ResolvePowers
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

def Single (F : ZFSet.{u}) := ∀ i y z, pair i y ∈ F → pair i z ∈ F → y = z

def LeastAt (R U F t i y : ZFSet.{u}) :=
  pair i y ∈ R ∧ ∃ l ∈ t, pair y l ∈ F ∧
    ∀ z ∈ U, pair i z ∈ R → ∀ k ∈ l, pair z k ∉ F

theorem choose_relation (W : Space M) (hi : I ∈ M) (hu : Indexed M U) (hr : R ∈ M) :
    ∃ G ∈ M, Single G ∧
      (∀ i y, pair i y ∈ G → pair i y ∈ R) ∧
      ∀ i ∈ I, ∀ y ∈ U, pair i y ∈ R → ∃ z ∈ U, pair i z ∈ G := by
  obtain ⟨um,t,tm,it,F,fm,inj⟩ := hu
  have o := it.1.1
  let G := pairSep (LeastAt R U F t) I U
  have v := ((two hr um).cons fm).cons tm
  have gm : G ∈ M := relation W hi um v _
    ((Test.edge W Slot.new.up Slot.new (parameter v 2).up.up).and
     (Test.someIn W (parameter v 0).up.up
       ((Test.edge W Slot.new.up Slot.new (parameter v 1).up.up.up).and
        (Test.every W (parameter v 3).up.up.up
          ((Test.edge W Slot.new.up.up.up Slot.new (parameter v 2).up.up.up.up).imp
            (Test.every W Slot.new.up
              (Test.edge W Slot.new.up Slot.new (parameter v 1).up.up.up.up.up).not))))))
  refine ⟨G,gm,?_,fun _ _ m => (rel_pair.mp m).2.2.1,?_⟩
  · intro i y z p q
    obtain ⟨_,yu,ry,k,kt,yk,small⟩ := rel_pair.mp p
    obtain ⟨_,zu,rz,l,lt,zl,low⟩ := rel_pair.mp q
    rcases o.2.2 _ kt _ lt with a|a|a
    · exact (low y yu ry k a yk).elim
    · exact inj.2 _ _ _ (a ▸ yk) zl
    exact (small z zu rz l a zl).elim
  intro i hi' y yu ry
  obtain ⟨k,yk,_⟩ := inj.1.2 _ yu
  obtain ⟨l,⟨lt,⟨z,zu,rz,zl⟩,least⟩,_⟩ :=
    o.least (d := fun l => ∃ z ∈ U, pair i z ∈ R ∧ pair z l ∈ F)
      ⟨k,(pair_mem_prod.mp (inj.1.1 yk)).2,y,yu,ry,yk⟩
  exact ⟨z,zu,rel_pair.mpr ⟨hi',zu,rz,l,lt,zl,fun a ha h j hj e => least j hj ⟨a,ha,h,e⟩⟩⟩

def Before (U R f i : ZFSet.{u}) :=
  ∀ j ∈ i, ∀ z ∈ U, pair j z ∈ f ↔ pair (pair j (part j U f)) z ∈ R

def histories (I U X R : ZFSet.{u}) :=
  pairSep (fun i z => ∃ f ∈ X, Before U R f i ∧ pair (pair i (part i U f)) z ∈ R) I U

theorem part_agree (o : OrdinalSet i) (a : Before U R f i) (b : Before U R g i) :
    part i U f = part i U g := by
  induction i using ZFSet.inductionOn with
  | _ i ih =>
    apply ZFSet.ext
    intro v
    by_cases h : v ∈ prod i U
    · obtain ⟨j,hj,z,hz,rfl⟩ := mem_prod.mp h
      have e := ih j hj (o.sub hj) (fun k hk => a k (o.1 _ hj _ hk))
        (fun k hk => b k (o.1 _ hj _ hk))
      rw [part_pair,part_pair,a j hj z hz,b j hj z hz,e]
    simp only [part,mem_inter,h,and_false]

theorem histories_read (o : OrdinalSet I) (m : histories I U X R ∈ X) :
    Before U R (histories I U X R) I := by
  intro i
  induction i using ZFSet.inductionOn with
  | _ i ih =>
    intro hi z hz
    have prior : Before U R (histories I U X R) i := fun j hj => ih _ hj (o.1 _ hi _ hj)
    refine rel_pair.trans ⟨?_,fun h => ⟨hi,hz,_,m,prior,h⟩⟩
    rintro ⟨_,_,f,_,a,k⟩
    rwa [← part_agree (o.sub hi) a prior]

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end

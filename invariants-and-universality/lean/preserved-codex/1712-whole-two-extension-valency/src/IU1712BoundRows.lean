import IU1712Assembly
/-! Collecting one injection per original row in the generic extension, using the well-order of names. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2800000
noncomputable section
universe u
namespace IU1712.Stock
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code IU1712.Join
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {J I : Type u} {K L X Y : ZFSet.{u}} {r v : Cardinal.{u}} {l : Levels r} {m : Arrow}
local notation "Alg" => PosetRO P
local notation "Vtx" => DeltaCount.Stage r
local notation "Matrix" => BooleanSimpleGraph Alg Vtx
local notation "Base" => ord r.ord
local notation "lab" => atOrd r.ord
local notation "Ext" => extension S.forcing G
local notation "Raw" => Relative.Code S.forcing
local notation "pc" => S.code.carrier
local notation "pt" => S.code.tag
variable (b : GroundZF S.M) (ac : OrdinalChoice S.M) (g : Generic S.forcing G)

variable {N D : ZFSet.{u}} {A : Type (u+1)} {c : Env N A}

def Bounds (N X L D : ZFSet.{u}) : Prop :=
  ∀ x ∈ X, ∃ a ∈ L, ∃ R ∈ N, Code.Match N R ∧
    ∀ y ∈ L, pair x y ∈ D → ∃ i ∈ a, pair y i ∈ R

def Fit (N L D x a R : ZFSet.{u}) : Prop :=
  ∃ C ∈ N, Neighbors L D x C ∧ Injects C a R

def fitTest (U : Space N) {l d x a e : A → ZFSet.{u}} (hl : Slot c l) (hd : Slot c d)
    (hx : Slot c x) (ha : Slot c a) (he : Slot c e) :
    Test c (fun w => Fit N (l w) (d w) (x w) (a w) (e w)) :=
  Test.ex ((Test.Neighbors U hl.up hd.up hx.up Slot.new).and (Test.inj U Slot.new ha.up he.up))

theorem subOrd {a : ZFSet.{u}} (h : a ∈ Base) : a ⊆ Base := by
  obtain ⟨i,rfl⟩ := (ordSlots _).onto _ h
  intro z hz
  obtain ⟨j,rfl⟩ := (ordSlots i.toOrd.val).onto _ hz
  exact ZFSet.mk_mem_iff.mpr (ordPreset_mem_of_lt (j.toOrd.property.trans i.toOrd.property))

def BoundRows (N X L D T W : ZFSet.{u}) : Prop :=
  ∀ x ∈ X, (∃ a ∈ L, pair x a ∈ T) ∧
    (∀ y ∈ L, ∀ z ∈ L, ∀ i ∈ L, pair x (pair y i) ∈ W → pair x (pair z i) ∈ W → y = z) ∧
    ∀ a ∈ L, pair x a ∈ T → ∀ y ∈ L, pair x y ∈ D → ∃ i ∈ a, pair x (pair y i) ∈ W ∧ i ∈ N

include b ac g in
theorem boundRows (hx : X ∈ S.M) (hl : Base ∈ S.M) (hd : D ∈ Ext)
    (h : Bounds Ext X Base D) :
    ∃ T ∈ Ext, ∃ W ∈ Ext, BoundRows Ext X Base D T W := by
  have U := generic_space b g
  have inc := ground_subset_extension S.forcing (b.basic.checkFragment S.forcing) g
  have hL := inc hl
  have hX := inc hx
  obtain ⟨Y,bank,list⟩ := listedPower b g ac ((ground_space S.forcing b).prod hl hl)
  have v := two hL hd
  obtain ⟨Z,hz,_,z⟩ := cutPairs U hX bank.1 v
    (d := fun x R => ∃ a ∈ Base, Fit Ext Base D x a R)
    (Test.someIn U (parameter v 0).up.up (fitTest U (parameter v 0).up.up.up
      (parameter v 1).up.up.up Slot.new.up.up Slot.new Slot.new.up))
  obtain ⟨F,hf,_,keep,choose⟩ := chooseRows U hX bank.1 hz list
  have pars := (two hf bank.1).cons hd
  obtain ⟨W,hw,_,w⟩ := cutPairs U hX (U.prod hL hL) pars
    (d := fun x p => ∃ R ∈ Y, pair x R ∈ F ∧ p ∈ R)
    (Test.someIn U (parameter pars 2).up.up
      ((Test.edge U Slot.new.up.up Slot.new (parameter pars 1).up.up.up).and
        (Test.mem Slot.new.up Slot.new)))
  have args := pars.cons hL
  obtain ⟨T,ht,_,t⟩ := cutPairs U hX hL args
    (d := fun x a => ∃ R ∈ Y, pair x R ∈ F ∧ Fit Ext Base D x a R)
    (Test.someIn U (parameter args 3).up.up
      ((Test.edge U Slot.new.up.up Slot.new (parameter args 2).up.up.up).and
        (fitTest U (parameter args 0).up.up.up (parameter args 1).up.up.up
          Slot.new.up.up Slot.new.up Slot.new)))
  refine ⟨T,ht,W,hw,?_⟩
  intro x xX
  obtain ⟨a,ha,E,he,mat,cover⟩ := h _ xX
  have param := two (U.down hX xX) hd
  obtain ⟨C,hc,k⟩ := select U hL param (Test.edge U (parameter param 0) input (parameter param 1))
  have c : Neighbors Base D x C :=
    ⟨fun _ h => ((k _).mp h).1,fun _ hy => (k _).trans (and_iff_right hy)⟩
  obtain ⟨R,hr,inj⟩ := toBelow U hc (U.down hL ha)
    ⟨E,he,mat,fun y hy => cover _ (c.1 _ hy) ((c.2 _ (c.1 _ hy)).mp hy)⟩
  have ry : R ∈ Y := by
    refine (bank.2 R).mpr ⟨hr,?_⟩
    intro p hp
    obtain ⟨y,hy,i,hi,rfl⟩ := mem_prod.mp (inj.1.1 hp)
    exact pair_mem_prod.mpr ⟨c.1 _ hy,subOrd ha hi⟩
  obtain ⟨B,fb,unique⟩ := choose _ xX ⟨_,ry,(z _ _).mpr ⟨xX,ry,a,ha,C,hc,c,inj⟩⟩
  obtain ⟨_,by',u,hu,fit⟩ := (z _ _).mp (keep _ _ fb)
  refine ⟨⟨_,hu,(t _ _).mpr ⟨xX,hu,B,by',fb,fit⟩⟩,?_,?_⟩
  · intro y _ v _ i _ yW vW
    obtain ⟨_,_,j,_,fj,ji⟩ := (w _ _).mp yW
    obtain ⟨_,_,k,_,fk,ki⟩ := (w _ _).mp vW
    obtain ⟨_,_,_,ib⟩ := fit
    exact ib.2 _ _ _ (unique j fj ▸ ji) (unique k fk ▸ ki)
  intro q hq xq y hy xy
  obtain ⟨_,_,Z,zy,fz,C',_,c',iz⟩ := (t _ _).mp xq
  obtain ⟨i,hi,yi⟩ := maps iz.1 ((c'.2 _ hy).mpr xy)
  have hi' := subOrd hq hi
  exact ⟨_,hi,(w _ _).mpr ⟨xX,pair_mem_prod.mpr ⟨hy,hi'⟩,Z,zy,fz,yi⟩,U.down hL hi'⟩

end IU1712.Stock
end

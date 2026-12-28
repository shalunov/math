import IU1712Fill
/-! Produce the internal collection of reverse-neighborhood maps needed by the original lift. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2700000
noncomputable section
universe u
namespace IU1712.Join
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code
variable {N L X Y Z D H K I E F T x y z a b : ZFSet.{u}} {m : Arrow}

variable (U : Space N)

def Row (N L D T i R : ZFSet.{u}) : Prop :=
  ∃ x ∈ L, ∃ y ∈ L, i = pair x y ∧ ∃ A ∈ N, ∃ C ∈ N,
    Neighbors L D x A ∧ Neighbors L T y C ∧ Injects C A R

variable {A : Type (u+1)} {c : Env N A}
include U in
def rowTest {l d t i r : A → ZFSet.{u}} (hl : Slot c l) (hd : Slot c d)
    (ht : Slot c t) (hi : Slot c i) (hr : Slot c r) :
    Test c (fun w => Row N (l w) (d w) (t w) (i w) (r w)) :=
  Test.someIn U hl (Test.someIn U hl.up
    ((Test.pairIs U Slot.new.up Slot.new hi.up.up).and
      (Test.ex (Test.ex
        ((Test.Neighbors U hl.up.up.up.up hd.up.up.up.up Slot.new.up.up.up Slot.new.up).and
          ((Test.Neighbors U hl.up.up.up.up ht.up.up.up.up Slot.new.up.up Slot.new).and
            (Test.inj U Slot.new Slot.new.up hr.up.up.up.up)))))))

include U in
theorem collect (hl : L ∈ N) (bank : Pow N (prod L L) K) (list : Listed N K) :
    Collect N L := by
  intro D hd T ht
  have hp := U.prod hl hl
  have hv := (two hd ht).cons hl
  obtain ⟨W,hw,_,w⟩ := cutPairs U hp bank.1 hv (d := Row N L D T)
    (rowTest U (parameter hv 0).up.up (parameter hv 1).up.up (parameter hv 2).up.up
      Slot.new.up Slot.new)
  obtain ⟨F,hf,_,keep,choose⟩ := chooseRows U hp bank.1 hw list
  have pars := two hf bank.1
  obtain ⟨C,hc,_,c⟩ := cutPairs U hp hp pars
    (d := fun i j => ∃ R ∈ K, pair i R ∈ F ∧ j ∈ R)
    (Test.someIn U (parameter pars 1).up.up
      ((Test.edge U Slot.new.up.up Slot.new (parameter pars 0).up.up.up).and
        (Test.mem Slot.new.up Slot.new)))
  refine ⟨C,hc,?_⟩
  intro x hx y hy b
  obtain ⟨A,ha,J,hj,d,t,E,he,e⟩ := (backIff U hl hd hl ht hx hy).mp b
  have xy : pair x y ∈ prod L L := pair_mem_prod.mpr ⟨hx,hy⟩
  have ek : E ∈ K := by
    refine (bank.2 E).mpr ⟨he,?_⟩
    intro z hz
    obtain ⟨u,hu,v,hv',rfl⟩ := mem_prod.mp (e.1.1 hz)
    exact pair_mem_prod.mpr ⟨t.1 u hu,d.1 v hv'⟩
  obtain ⟨R,r,uniq⟩ := choose _ xy ⟨E,ek,(w _ _).mpr
    ⟨xy,ek,x,hx,y,hy,rfl,A,ha,J,hj,d,t,e⟩⟩
  obtain ⟨_,rk,u,_,v,_,eq,P,_,Q,_,p,q,l⟩ := (w _ _).mp (keep _ _ r)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  refine ⟨R,U.down bank.1 rk,matchingOf l,?_,?_⟩
  · intro s hs ys
    obtain ⟨z,hz,sz⟩ := maps l.1 ((q.2 _ hs).mpr ys)
    exact ⟨z,p.1 _ hz,(p.2 _ (p.1 _ hz)).mp hz,sz⟩
  · intro s hs z hz
    rw [c]
    refine ⟨fun k => ⟨xy,pair_mem_prod.mpr ⟨hs,hz⟩,R,rk,r,k⟩,?_⟩
    rintro ⟨_,_,S,_,h,k⟩
    exact uniq S h ▸ k

theorem genericCollect {M : ZFSet.{u}} {P : InternalForcing M} {G : Set P.Conditions}
    (b : GroundZF M) (g : Generic P G) (ac : OrdinalChoice M) (hl : L ∈ M) :
    Collect (extension P G) L := by
  obtain ⟨_,bank,k⟩ := listedPower b g ac ((ground_space P b).prod hl hl)
  exact collect (generic_space b g) (ground_subset_extension P (b.basic.checkFragment P) g hl) bank k

end IU1712.Join
end

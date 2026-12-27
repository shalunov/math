import IU1772ResolveSelector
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

section
variable {A : Type (u+1)} {c : Env M A} {d l m s r : A → ZFSet.{u}} (W : Space M)
include W

def cutEdgeTest (hu : Slot c d) (hr : Slot c l) (hf : Slot c m) (hi : Slot c s) (hz : Slot c r) :
    Test c (fun v => pair (pair (s v) (part (s v) (d v) (m v))) (r v) ∈ l v) := by
  apply ((partTest W hi.up hu.up hf.up Slot.new).and
    (doubleEdge W hi.up Slot.new hz.up hr.up)).ex.iff_of
  intro v h
  have pm := inter_mem W (hf.inside h) (W.prod (hi.inside h) (hu.inside h))
  exact ⟨fun ⟨a,_,e,k⟩ => by dsimp only at e k; subst a; exact k,fun k => ⟨_,pm,rfl,k⟩⟩

def historyTest (hu : Slot c d) (hr : Slot c l) (hf : Slot c m) (hi : Slot c s) :
    Test c (fun v => Before (d v) (l v) (m v) (s v)) :=
  Test.every W hi (Test.every W hu.up
    ((Test.edge W Slot.new.up Slot.new hf.up.up).iff
      (cutEdgeTest W hu.up.up hr.up.up hf.up.up Slot.new.up Slot.new)))
end

theorem histories_mem (W : Space M) (hi : I ∈ M) (hu : U ∈ M) (hx : X ∈ M) (hr : R ∈ M) :
    histories I U X R ∈ M := by
  have v := (two hu hr).cons hx
  exact relation W hi hu v _ (Test.someIn W (parameter v 0).up.up
    ((historyTest W (parameter v 1).up.up.up (parameter v 2).up.up.up Slot.new Slot.new.up.up).and
      (cutEdgeTest W (parameter v 1).up.up.up (parameter v 2).up.up.up Slot.new Slot.new.up.up Slot.new.up)))

abbrev Rule := ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop
def Rules (M I X U : ZFSet.{u}) (r : Rule.{u}) :=
  pairSep (fun p z => split M p fun i f => r i f z) (prod I X) U

def Governed (I U f : ZFSet.{u}) (r : Rule.{u}) :=
  IsFunc I U f ∧ ∀ i ∈ I, ∀ z, pair i z ∈ f → r i (part i U f) z

def Defined (M I U : ZFSet.{u}) (r : Rule.{u}) :=
  ∀ X ∈ M, Rules M I X U r ∈ M

theorem recursive (W : Space M) (hi : I ∈ M) (o : OrdinalSet I) (hu : Indexed M U)
    {r : Rule.{u}} (code : Defined M I U r)
    (step : ∀ i ∈ I, ∀ f ∈ M, Governed i U f r → ∃ z ∈ U, r i f z) :
    ∃ f ∈ M, Governed I U f r := by
  have um := hu.1
  obtain ⟨X,hx⟩ := W.power (W.prod hi um)
  obtain ⟨R,rm,uniq,good,total⟩ := choose_relation W (W.prod hi hx.1) hu (code X hx.1)
  let f := histories I U X R
  have fm : f ∈ M := histories_mem W hi um hx.1 rm
  have fs : f ⊆ prod I U := rel_sub
  have read : Before U R f I := histories_read o ((hx.2 _).mpr ⟨fm,fs⟩)
  have rule (i) (h : i ∈ I) (z) (e : pair i z ∈ f) : r i (part i U f) z :=
    (split_iff.mp (rel_pair.mp (good _ _ ((read i h z (pair_mem_prod.mp (fs e)).2).mp e))).2.2).2.2
  refine ⟨_,fm,⟨fs,?_⟩,rule⟩
  intro i
  induction i using ZFSet.inductionOn with
  | _ i ih =>
    intro h
    have im := W.down hi h
    have m := inter_mem W fm (W.prod im um)
    have cx : part i U f ∈ X := (hx.2 _).mpr ⟨m,fun _ k => fs (mem_inter.mp k).1⟩
    have gov : Governed i U (part i U f) r := by
      refine ⟨⟨fun _ e => (mem_inter.mp e).2,?_⟩,?_⟩
      · intro j hj
        obtain ⟨z,k,un⟩ := ih j hj (o.1 _ h _ hj)
        exact ⟨z,part_pair.mpr ⟨k,hj,(pair_mem_prod.mp (fs k)).2⟩,fun _ l => un _ (part_pair.mp l).1⟩
      intro j hj y e
      have same : part j U (part i U f) = part j U f := by
        apply ZFSet.ext
        intro a
        rw [part,part,part,mem_inter,mem_inter,mem_inter]
        refine ⟨fun k => ⟨k.1.1,k.2⟩,fun k => ⟨⟨k.1,?_⟩,k.2⟩⟩
        obtain ⟨x,hx',z,hz,rfl⟩ := mem_prod.mp k.2
        exact pair_mem_prod.mpr ⟨o.2.1 _ h _ hj _ hx',hz⟩
      rw [same]
      exact rule j (o.1 _ h _ hj) y (part_pair.mp e).1
    obtain ⟨z,hz,rz⟩ := step i h _ m gov
    have ix := pair_mem_prod.mpr ⟨h,cx⟩
    obtain ⟨y,hy,ey⟩ := total _ ix z hz (rel_pair.mpr ⟨ix,hz,split_iff.mpr ⟨im,m,rz⟩⟩)
    exact ⟨y,(read i h y hy).mpr ey,fun w e =>
      uniq _ _ _ ((read i h w (pair_mem_prod.mp (fs e)).2).mp e) ey⟩

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end

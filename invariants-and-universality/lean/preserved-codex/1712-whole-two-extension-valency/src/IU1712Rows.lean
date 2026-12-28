import IU1712Relabel
import IU1772Relative
/-! Selecting rows by the first name in a ground ordinal enumeration. -/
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

/-- The axiom of choice in ordinal enumeration form, with the enumeration itself in M. -/
def OrdinalChoice (M : ZFSet.{u}) : Prop :=
  ∀ X ∈ M, ∃ O ∈ M, OrdinalSet O ∧ ∃ E ∈ M, Onto O X E

def Listed (N Y : ZFSet.{u}) : Prop :=
  ∃ O ∈ N, OrdinalSet O ∧ ∃ E ∈ N, Onto O Y E

include U in
theorem ontoComposite (hx : X ∈ N) (hy : Y ∈ N) (hz : Z ∈ N)
    (he : E ∈ N) (hf : F ∈ N) (e : Onto X Y E) (f : Onto Y Z F) :
    ∃ R ∈ N, Onto X Z R := by
  have hv := (two he hf).cons hy
  obtain ⟨R,hr,sub,r⟩ := cutPairs U hx hz hv
    (d := fun i j => ∃ t ∈ Y, pair i t ∈ E ∧ pair t j ∈ F)
    (Test.someIn U (parameter hv 0).up.up
      ((Test.edge U Slot.new.up.up Slot.new (parameter hv 1).up.up.up).and
        (Test.edge U Slot.new Slot.new.up (parameter hv 2).up.up.up)))
  refine ⟨R,hr,⟨sub,?_⟩,?_⟩
  · intro i hi
    obtain ⟨j,hj,ij⟩ := maps e.1 hi
    obtain ⟨k,hk,jk⟩ := maps f.1 hj
    refine ⟨k,(r _ _).mpr ⟨hi,hk,j,hj,ij,jk⟩,?_⟩
    intro l il
    obtain ⟨_,_,t,_,it,tl⟩ := (r _ _).mp il
    obtain rfl := (e.1.2 _ hi).unique it ij
    exact (f.1.2 _ hj).unique tl jk
  · intro k hk
    obtain ⟨j,hj,jk⟩ := f.2 _ hk
    obtain ⟨i,hi,ij⟩ := e.2 _ hj
    exact ⟨i,hi,(r _ _).mpr ⟨hi,hk,j,hj,ij,jk⟩⟩

theorem listedPower {M : ZFSet.{u}} {P : InternalForcing M} {G : Set P.Conditions}
    (b : GroundZF M) (g : Generic P G) (ac : OrdinalChoice M) (hx : X ∈ M) :
    ∃ Y, Pow (extension P G) X Y ∧ Listed (extension P G) Y := by
  obtain ⟨A,p,C,t⟩ := power_names P b hx
  obtain ⟨q,F,hf,f⟩ := t g
  obtain ⟨O,ho,o,E,he,e⟩ := ac _ p.1
  have inc := ground_subset_extension P (b.basic.checkFragment P) g
  exact ⟨_,q,O,inc ho,o,ontoComposite (generic_space b g) (inc ho) (inc p.1)
    q.1 (inc he) hf e f⟩

def First (_N Y O E T x y : ZFSet.{u}) : Prop :=
  ∃ i ∈ O, pair i y ∈ E ∧ pair x y ∈ T ∧
    ∀ j ∈ i, ∀ z ∈ Y, pair j z ∈ E → pair x z ∉ T

variable {A : Type (u+1)} {c : Env N A}

include U in
def firstTest {y o e t a b : A → ZFSet.{u}} (hy : Slot c y) (ho : Slot c o)
    (he : Slot c e) (ht : Slot c t) (ha : Slot c a) (hb : Slot c b) :
    Test c (fun w => First N (y w) (o w) (e w) (t w) (a w) (b w)) :=
  Test.someIn U ho ((Test.edge U Slot.new hb.up he.up).and
    ((Test.edge U ha.up hb.up ht.up).and
      (Test.every U Slot.new (Test.every U hy.up.up
        ((Test.edge U Slot.new.up Slot.new he.up.up.up).imp
          (Test.edge U ha.up.up.up Slot.new ht.up.up.up).not)))))

/- A partial function. Its domain is exactly the nonempty rows of T. -/
include U in
theorem chooseRows (hx : X ∈ N) (hy : Y ∈ N) (ht : T ∈ N) (list : Listed N Y) :
    ∃ F ∈ N, F ⊆ prod X Y ∧ (∀ a b, pair a b ∈ F → pair a b ∈ T) ∧
      ∀ x ∈ X, (∃ y ∈ Y, pair x y ∈ T) → ∃! y, pair x y ∈ F := by
  obtain ⟨O,ho,o,E,he,e⟩ := list
  have hv := ((two he ht).cons ho).cons hy
  obtain ⟨F,hf,s,k⟩ := cutPairs U hx hy hv (d := First N Y O E T)
    (firstTest U (parameter hv 0).up.up (parameter hv 1).up.up
      (parameter hv 2).up.up (parameter hv 3).up.up Slot.new.up Slot.new)
  refine ⟨F,hf,s,?_,?_⟩
  · intro a b ab
    obtain ⟨_,_,_,_,_,t,_⟩ := (k _ _).mp ab
    exact t
  rintro a ha ⟨b,hb,ab⟩
  obtain ⟨j,hj,jb⟩ := e.2 b hb
  obtain ⟨i,⟨hi,⟨y,hy',iy,ay⟩,min⟩,unique⟩ := o.least
    (d := fun i => ∃ y ∈ Y, pair i y ∈ E ∧ pair a y ∈ T) ⟨j,hj,b,hb,jb,ab⟩
  refine ⟨y,(k _ _).mpr ⟨ha,hy',i,hi,iy,ay,fun l hl z hz lz az => min l hl ⟨z,hz,lz,az⟩⟩,?_⟩
  intro z az
  obtain ⟨_,hz,l,hl,lz,t,r⟩ := (k _ _).mp az
  have eq := unique l ⟨hl,⟨z,hz,lz,t⟩,by rintro p hp ⟨w,hw,pw,aw⟩; exact r _ hp w hw pw aw⟩
  exact (e.1.2 _ hi).unique (eq ▸ lz) iy

end IU1712.Join
end

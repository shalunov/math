import IU1772Powers
/-! Reusable membership tests. Every Test carries a first-order formula together with its pointwise satisfaction theorem. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


variable {N : ZFSet.{u}} {A : Type (u+1)}

structure Env (N : ZFSet.{u}) (A : Type (u+1)) where
  fit : A → Prop
  env : A → Nat → ZFSet.{u}

def Env.more (c : Env N A) : Env N (ZFSet.{u} × A) :=
  ⟨fun w => w.1 ∈ N ∧ c.fit w.2,fun w => push w.1 (c.env w.2)⟩

structure Slot (c : Env N A) (x : A → ZFSet.{u}) where
  idx : Nat
  sound : ∀ w, c.fit w → c.env w idx = x w ∧ x w ∈ N

structure Test (c : Env N A) (f : A → Prop) where
  code : Sentence
  sound : ∀ w, c.fit w → (Holds N (c.env w) code ↔ f w)

variable {c : Env N A} {x y z : A → ZFSet.{u}} {f g : A → Prop}

def Slot.new : Slot c.more Prod.fst := ⟨0,fun _ h => ⟨rfl,h.1⟩⟩

def Slot.up (hx : Slot c x) : Slot c.more (fun w => x w.2) := by
  obtain ⟨i,h⟩ := hx
  exact ⟨i+1,fun w hw => h w.2 hw.2⟩

theorem Slot.inside (hx : Slot c x) {w} (hw : c.fit w) : x w ∈ N := by
  obtain ⟨i,h⟩ := hx
  exact (h w hw).2

def Test.eq (hx : Slot c x) (hy : Slot c y) : Test c (fun w => x w = y w) := by
  obtain ⟨i,h⟩ := hx
  obtain ⟨j,k⟩ := hy
  exact ⟨.eq i j,fun w hw => by rw [Holds,(h w hw).1,(k w hw).1]⟩

def Test.mem (hx : Slot c x) (hy : Slot c y) : Test c (fun w => x w ∈ y w) := by
  obtain ⟨i,h⟩ := hx
  obtain ⟨j,k⟩ := hy
  exact ⟨.mem i j,fun w hw => by rw [Holds,(h w hw).1,(k w hw).1]⟩

def Test.and (hf : Test c f) (hg : Test c g) : Test c (fun w => f w ∧ g w) := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,k⟩ := hg
  exact ⟨.conj a b,fun w hw => by rw [Holds,h w hw,k w hw]⟩

def Test.not (hf : Test c f) : Test c (fun w => ¬ f w) := by
  obtain ⟨a,h⟩ := hf
  exact ⟨.neg a,fun w hw => by rw [Holds,h w hw]⟩

def Test.iff_of (hf : Test c f) (e : ∀ w, c.fit w → (f w ↔ g w)) : Test c g := by
  obtain ⟨a,h⟩ := hf
  exact ⟨a,fun w hw => (h w hw).trans (e w hw)⟩

def Test.imp (hf : Test c f) (hg : Test c g) : Test c (fun w => f w → g w) :=
  (hf.and hg.not).not.iff_of fun _ _ => by simp

def Test.or (hf : Test c f) (hg : Test c g) : Test c (fun w => f w ∨ g w) :=
  (hf.not.and hg.not).not.iff_of fun _ _ => by tauto

def Test.iff (hf : Test c f) (hg : Test c g) : Test c (fun w => f w ↔ g w) :=
  ((hf.imp hg).and (hg.imp hf)).iff_of fun _ _ => iff_iff_implies_and_implies.symm

variable {b : ZFSet.{u} × A → Prop}

def Test.ex (hb : Test c.more b) : Test c (fun w => ∃ t ∈ N, b (t,w)) := by
  obtain ⟨a,h⟩ := hb
  refine ⟨.ex a,fun w hw => ?_⟩
  rw [Holds]
  exact exists_congr fun t => and_congr_right fun ht => h (t,w) ⟨ht,hw⟩

def Test.all (hb : Test c.more b) : Test c (fun w => ∀ t ∈ N, b (t,w)) :=
  hb.not.ex.not.iff_of fun _ _ => by simp

variable (U : Space N)

include U in
def Test.someIn (hx : Slot c x) (hb : Test c.more b) :
    Test c (fun w => ∃ t ∈ x w, b (t,w)) := by
  apply ((Test.mem Slot.new hx.up).and hb).ex.iff_of
  intro w hw
  exact ⟨fun ⟨t,_,ht,h⟩ => ⟨t,ht,h⟩,fun ⟨t,ht,h⟩ => ⟨t,U.down (hx.inside hw) ht,ht,h⟩⟩

include U in
def Test.every (hx : Slot c x) (hb : Test c.more b) :
    Test c (fun w => ∀ t ∈ x w, b (t,w)) := by
  apply ((Test.mem Slot.new hx.up).imp hb).all.iff_of
  intro w hw
  exact ⟨fun h t ht => h t (U.down (hx.inside hw) ht) ht,fun h t _ ht => h t ht⟩

include U in
def Test.twins (hx : Slot c x) (hy : Slot c y) (hz : Slot c z) :
    Test c (fun w => z w = ({x w,y w} : ZFSet.{u})) := by
  apply ((Test.mem hx hz).and ((Test.mem hy hz).and
    (Test.every U hz ((Test.eq Slot.new hx.up).or (Test.eq Slot.new hy.up))))).iff_of
  intro w _
  constructor
  · rintro ⟨h,k,a⟩
    apply ZFSet.ext
    intro t
    rw [mem_pair]
    exact ⟨a t,fun ht => ht.elim (fun e => e.symm ▸ h) (fun e => e.symm ▸ k)⟩
  · intro h
    rw [h]
    exact ⟨mem_pair.mpr (.inl rfl),mem_pair.mpr (.inr rfl),fun _ => mem_pair.mp⟩

include U in
def Test.pairIs (hx : Slot c x) (hy : Slot c y) (hz : Slot c z) :
    Test c (fun w => z w = pair (x w) (y w)) := by
  apply (Test.ex (Test.ex ((Test.twins U hx.up.up hx.up.up Slot.new.up).and
    ((Test.twins U hx.up.up hy.up.up Slot.new).and
      (Test.twins U Slot.new.up Slot.new hz.up.up))))).iff_of
  intro w hw
  constructor
  · rintro ⟨a,_,b,_,ha,hb,hz'⟩
    change z w = ({a,b} : ZFSet.{u}) at hz'
    dsimp only at ha hb
    rw [hz',ha,hb,pair_eq_singleton]
    rfl
  · intro e
    exact ⟨_,U.double (hx.inside hw) (hx.inside hw),_,U.double (hx.inside hw) (hy.inside hw),
      rfl,rfl,by change z w = ({{x w,x w},{x w,y w}} : ZFSet.{u}); rw [pair_eq_singleton]; exact e⟩

include U in
def Test.edge (hx : Slot c x) (hy : Slot c y) (hz : Slot c z) :
    Test c (fun w => pair (x w) (y w) ∈ z w) := by
  apply (Test.someIn U hz (Test.pairIs U hx.up hy.up Slot.new)).iff_of
  intro w _
  exact ⟨fun ⟨t,ht,e⟩ => e ▸ ht,fun h => ⟨_,h,rfl⟩⟩

def root (N : ZFSet.{u}) (v : Nat → ZFSet.{u}) : Env N ZFSet.{u} := ⟨fun t => t ∈ N,fun t => push t v⟩

def input {v : Nat → ZFSet.{u}} : Slot (root N v) id := ⟨0,fun _ h => ⟨rfl,h⟩⟩

def parameter {v : Nat → ZFSet.{u}} (hv : Params N v) (i : Nat) :
    Slot (root N v) (fun _ => v i) := ⟨i+1,fun _ _ => ⟨rfl,hv i⟩⟩

include U in
theorem select {X : ZFSet.{u}} (hx : X ∈ N) {v} (hv : Params N v)
    {d : ZFSet.{u} → Prop} (hd : Test (root N v) d) :
    ∃ Y ∈ N, ∀ z, z ∈ Y ↔ z ∈ X ∧ d z := by
  obtain ⟨a,h⟩ := hd
  obtain ⟨Y,hY,k⟩ := U.sep hx hv a
  refine ⟨Y,hY,fun z => (k z).trans (and_congr_right fun hz => h z (U.down hx hz))⟩

end MixedBV.Ground.Relative
end

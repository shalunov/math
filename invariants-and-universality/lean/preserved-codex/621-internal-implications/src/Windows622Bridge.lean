import RegularSquares621
import IU622Mycielski

open IU16410 IU823FO IU622F Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4500
universe u
namespace IU621.Fusion
variable {M : Model.{u}} {x y a b f F C : M.obj} {m n i v w : N M}

theorem as622 (h : ZF M.toSets) : IU622.ZF M.toSets :=
  ⟨h.ext,h.empty,h.pair,h.union,h.power,h.infinity,h.foundation,h.separation,h.replacement,h.application⟩

theorem graphEq (h : ZF M.toSets) :
    (native M).Map f a b ↔ M.Map f a b :=
  (IU622.graph_iff (zf M) _ _ _).symm.trans (IU622.graph_iff (as622 h) _ _ _)

theorem readEq (h : ZF M.toSets) (mf : M.Map f a b) (hx : M.mem x a) :
    read M f x = M.app f x :=
  pick_spec (mf.2 _ hx).2 (fun _ e => (h.map_eval mf e).2.symm)

theorem naturalAt (h : ZF M.toSets) (mf : M.Map f M.omega M.two) (i : N M) :
    (val M f i).v = M.app f i.v := by
  have p : M.mem (M.app f i.v) M.omega := by
    rcases h.binary.mp (mf.2 _ i.ok).1 with e|e
    · rw [e]; exact h.zero
    · rw [e]; exact h.next h.zero
  unfold val asN
  rw [readEq h mf i.ok,dite_eq_left p]

def Match (M : Model.{u}) (x : M.obj) (w : N M) : Prop :=
  ∀ i, i < lo w → (M.mem i.v x ↔ bool (look w i) = 1)

theorem fitMatch (h : ZF M.toSets) (s : Support M.toSets x a)
    (mx : M.Map x M.omega M.two) (e : IU622F.Fits M x w) : Match M a w := by
  intro k hk
  rw [s.bit h mx k.ok,← naturalAt h mx k,e k hk]
  exact ⟨fun t => N.ext t,fun t => congrArg N.v t⟩

theorem matching (w : N M) : ∃ x, M.mem x (Cantor M.toSets) ∧ Match M x w := by
  have st : Inside (look w) := graph_exists (by fw)
  refine ⟨_,(M.power_spec _ _).mpr (tape (look w)).sub,?_⟩
  intro i _
  rw [st.spec.2]
  unfold IU823FO.bool
  split
  next e => exact iff_of_false (fun ne => ne e) (Ne.symm nz)
  next e => exact iff_of_true e rfl

theorem Match.restrict (e : Match M x w) (t : Near M.toSets x (lo w).v y) :
    Match M y w := fun i hi => (t _ hi).symm.trans (e i hi)

theorem extendWord (hx : M.mem x (Cantor M.toSets)) (e : Match M x w) (le : lo w ≤ n) :
    ∃ r, Pre w r ∧ ∀ y, Match M y r → Near M.toSets x n.v y := by
  let a : Real M := ⟨x,(M.power_spec _ _).mp hx⟩
  let t := tab (S n) (bit a)
  have sz : lo t = S n := lo_tab _ _
  have lt : lo w < lo t := by rw [sz]; exact ltS.mpr le
  have sz' : lo (put w t) = S n := by rw [size_put,stop,ite_eq_left lt,sz]
  refine ⟨put w t,prePut _ _,?_⟩
  intro y d j hj
  let k : N M := ⟨j,(IU622.nat_sub (zf M) _ n.ok _ hj)⟩
  have kn : k < n := hj
  have kt : k < lo (put w t) := by rw [sz']; exact ltS.mpr (.inr kn)
  refine Iff.trans ?_ (d k kt).symm
  rw [look_put kt]
  split
  next u => exact e _ u
  next =>
    have q : look t k = bit a k := look_tab (bitIn _) (ltS.mpr (.inr kn))
    rw [q,bit_bool]
    change M.mem k.v a.v ↔ bit a k = 1
    unfold bit
    split
    next r => exact iff_of_true r rfl
    next r => exact iff_of_false r (Ne.symm nz)

def PassTwo (M : Model.{u}) (F : M.obj) (m j w : N M) : Prop :=
  m = 1 → ∀ x y, M.mem x (M.power M.omega) → M.mem y (M.power M.omega) →
    Match M x (look w 0) → Match M y (look w 1) → ¬ M.atPair (read M F j.v) x y

theorem twoTable (h : ZF M.toSets) (F : M.obj) :
    ∃ W, ∀ m j w : N M, Cell W m j w ↔ PassTwo M F m j w := by
  let p := fun z => ∃ m j w : N M, z = M.ordered (cp m j).v w.v ∧ PassTwo M F m j w
  have d : D (base M) p := by
    unfold p PassTwo Match Sets.atPair
    fw
  obtain ⟨W,hw⟩ := sep (box M.toSets M.omega M.omega) d
  refine ⟨W,?_⟩
  intro m j w
  constructor
  · intro k
    obtain ⟨_,m',j',w',q,t⟩ := (hw _).mp k
    obtain ⟨e₁,e₂⟩ := op_inj q
    obtain ⟨rfl,rfl⟩ := cp_inj (N.ext e₁)
    have r : w = w' := N.ext e₂
    subst w'
    exact t
  · exact fun t => (hw _).mpr ⟨h.in_box (cp m j).ok w.ok,m,j,w,rfl,t⟩

end IU621.Fusion

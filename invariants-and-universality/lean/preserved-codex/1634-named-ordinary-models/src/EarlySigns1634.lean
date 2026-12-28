import RawSpace1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c i x y z w q d e r p f g s J X : ZFSet.{u}}
    {P : Plain M a b c}

def Lands (M A z : ZFSet.{u}) :=
  (∃ x ∈ M, ∃ t ∈ M, t = pair x z ∧ A = pair ∅ t) ∨ A = pair one z

def Targets (M r d : ZFSet.{u}) :=
  ∀ i ∈ M, ∀ A ∈ M, pair i A ∈ r → ∃ z ∈ d, Lands M A z

def Tiny (M u w : ZFSet.{u}) :=
  ∃ q ∈ M, ∃ d ∈ M, ∃ e ∈ M, ∃ r ∈ M, PartsG M u q d e r ∧ d ⊆ w ∧ Targets M r d

def EarlySign (P : Plain M a b c) (J i x y w p : ZFSet.{u}) (v : Bool) :=
  ∃ U ∈ M, ∃ V ∈ M, Listed M J i U V ∧ ∃ u ∈ M,
    pair (pair x y) u ∈ (if v then U else V) ∧
    Tiny M u w ∧ FullLe M P.locked.orderCode p u

theorem EarlySign.monotone {l₀ : ZFSet.{u}} {v : Bool} (h : EarlySign P J i x y w (GData p f g s) v)
    (l : pair q p ∈ P.locked.orderCode) (a : Induces d e f g) (m : s ⊆ r)
    (dm : d ∈ M) (em : e ∈ M) (rm : r ∈ M) (B : Ground M l₀) :
    EarlySign P J i x y w (GData q d e r) v := by
  obtain ⟨U,u,V,t,j,z,zm,b,k,o⟩ := h
  have mk := k
  obtain ⟨_,_,_,n,_,n',_,n'',h,_⟩ := k
  obtain rfl := partsG_eq h
  obtain ⟨lp,c,y⟩ := raw_parts P.locked o
  exact ⟨U,u,V,t,j,_,zm,b,mk,raw_full B P.locked dm em rm n n' n''
    (order_mid P.locked l lp) (a.then_le c) (fun _ v => m (y v))⟩

theorem EarlySign.expand {v : Bool} (h : EarlySign P J i x y w p v) (a : w ⊆ z) :
    EarlySign P J i x y z p v := by
  obtain ⟨U,u,V,t,j,b,bm,k,⟨q,m,d,n,e,l,r,s,h,g,n0⟩,o⟩ := h
  exact ⟨U,u,V,t,j,b,bm,k,⟨q,m,d,n,e,l,r,s,h,(fun _ b => a (g b)),n0⟩,o⟩

include B in
theorem EarlySign.sound {O H T} {C : Comparison P O H} {U V} {v : Bool}
    (h : EarlySign P J i x y w (Front M i q d e r) v)
    (k : Book P J) (j : Listed M J i U V) (a : SignedBank C.graph (prod b b) b T U V)
    (m : GView C q d e r) :
    Attests C.graph (if v then U else V) x y (GData q d e r) := by
  obtain ⟨A,_,D,_,t,u,_,f,_,l⟩ := h
  obtain ⟨rfl,rfl⟩ := k.unique t j
  have sub : (if v then A else D) ⊆ prod (prod b b) C.graph.carrier := by
    split
    · exact a.yesSub
    exact a.noSub
  have uc := (pair_mem_prod.mp (sub f)).2
  obtain ⟨_,_,_,_,rfl,y⟩ := graph_view C uc
  obtain ⟨a,g,z⟩ := raw_parts P.locked l
  refine ⟨_,uc,?_,f⟩
  exact gdata_order B m y a g (fun _ o => (trunc_cut M i r).1 (z o))


def EarlyRow (P : Plain M a b c) (J X : ZFSet.{u}) (v : Bool) :=
  relation (prod (prod c (prod b b)) b) X (fun z p => ∃ i ∈ M, ∃ x ∈ M, ∃ y ∈ M,
    ∃ w ∈ M, ∃ u ∈ M, ∃ t ∈ M, u = pair x y ∧ t = pair i u ∧ z = pair t w ∧
      EarlySign P J i x y w p v)

set_option maxHeartbeats 8600000 in
include B in
theorem early_in (bm : b ∈ M) (cm : c ∈ M) (jm : J ∈ M) (k : RawSpace P X)
    (v : Bool) : EarlyRow P J X v ∈ M := by
  have u := B.space
  have L := u.prod (u.prod cm (u.prod bm bm)) bm
  have a := ((two jm P.locked.order_mem).cons (B.transitive B.bits zero_digit)).cons (B.transitive B.bits one_digit)
  have w := (a.cons k.mem).cons L
  apply relation_mem u L k.mem a
  cases v <;> simp only [EarlySign,Listed,SlotFor,Tiny,Targets,Lands,PartsG,Bool.false_eq_true,↓reduceIte]
  all_goals space_def u w
  all_goals exact Slot.new.up.up.up.up.up.up.up.up.up.up.up.up.up

end IU1634.Internal

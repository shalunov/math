import MatchedBlocks1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c I X V j p D R E S A Z : ZFSet.{u}}

def ActiveRow (M p j i r : ZFSet.{u}) :=
  ∃ x ∈ M, ∃ y ∈ M, ∃ d ∈ M, p = pair x y ∧ i ∈ d ∧
    ((j = pair ∅ i ∧ x = pair d r) ∨ (j = pair one i ∧ y = pair d r))

def Matches (M b r i A : ZFSet.{u}) := ∀ z ∈ M, z ∈ b → (z ∈ A ↔ pair i z ∈ r)
def Known (M b p j A : ZFSet.{u}) :=
  ∃ i ∈ M, ∃ r ∈ M, ActiveRow M p j i r ∧ Matches M b r i A
def Banned (M b p j A : ZFSet.{u}) :=
  ∃ i ∈ M, ∃ r ∈ M, ActiveRow M p j i r ∧ ¬ Matches M b r i A

def RowTest (M b p z : ZFSet.{u}) := ∃ j ∈ M, ∃ A ∈ M, z = pair j A ∧ Known M b p j A
def BanTest (M b p z : ZFSet.{u}) := ∃ j ∈ M, ∃ A ∈ M, z = pair j A ∧ Banned M b p j A

theorem active_unique {i r i' r'} (e : ActiveRow M p j i r) (t : ActiveRow M p j i' r') :
    i = i' ∧ r = r' := by
  obtain ⟨_,_,_,_,_,_,rfl,_,u⟩ := e
  obtain ⟨_,_,_,_,_,_,g,_,v⟩ := t
  obtain ⟨rfl,rfl⟩ := pair_inj.mp g
  rcases u with ⟨rfl,u⟩|⟨rfl,u⟩ <;> rcases v with ⟨l,v⟩|⟨l,v⟩
  · exact ⟨(pair_inj.mp l).2,(pair_inj.mp (u.symm.trans v)).2⟩
  · exact (zero_ne_one (pair_inj.mp l).1).elim
  · exact (zero_ne_one (pair_inj.mp l).1.symm).elim
  exact ⟨(pair_inj.mp l).2,(pair_inj.mp (u.symm.trans v)).2⟩

theorem active_sub {i r} (e : ActiveRow M (pair (pair D R) (pair E S)) j i r) :
    j ∈ prod digits (D ∪ E) := by
  obtain ⟨_,_,_,_,_,_,q,t,h⟩ := e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp q
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact pair_mem_prod.mpr ⟨zero_digit,mem_union.mpr (.inl ((pair_inj.mp h).1.symm ▸ t))⟩
  exact pair_mem_prod.mpr ⟨one_digit,mem_union.mpr (.inr ((pair_inj.mp h).1.symm ▸ t))⟩

theorem ban_excludes (k : RowTest M b p Z) (l : BanTest M b p Z) : False := by
  obtain ⟨_,_,_,_,rfl,_,_,_,_,u,v⟩ := k
  obtain ⟨_,_,_,_,h,_,_,_,_,a,t⟩ := l
  obtain ⟨rfl,rfl⟩ := pair_inj.mp h
  obtain ⟨rfl,rfl⟩ := active_unique u a
  exact t v

include B in
theorem known_unique {A'} (bm : b ∈ M) (u : A ⊆ b) (v : A' ⊆ b)
    (e : Known M b p j A) (t : Known M b p j A') : A = A' := by
  obtain ⟨_,_,_,_,i,r⟩ := e
  obtain ⟨_,_,_,_,k,l⟩ := t
  obtain ⟨rfl,rfl⟩ := active_unique i k
  have w (x) (a : x ∈ b) := (r x (B.transitive bm a) a).trans (l x (B.transitive bm a) a).symm
  exact ZFSet.ext fun x => ⟨fun m => (w _ (u m)).mp m,fun m => (w _ (v m)).mpr m⟩

include B in
theorem cells_in (im : I ∈ M) (xm : X ∈ M) (bm : b ∈ M) :
    relation I X (RowTest M b) ∈ M ∧ relation I X (BanTest M b) ∈ M := by
  have z := B.transitive B.bits zero_digit
  have o := B.transitive B.bits one_digit
  constructor
  · apply B.rel im xm
    unfold RowTest Known ActiveRow Matches
    internal_def
  apply B.rel im xm
  unfold BanTest Banned ActiveRow Matches
  internal_def

end IU1634.Internal

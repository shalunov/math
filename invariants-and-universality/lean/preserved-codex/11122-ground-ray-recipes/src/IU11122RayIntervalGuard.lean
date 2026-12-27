import IU11122OpenCatalogEnumeration

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b S c g Q K H R A B L U e f t n m x y q p i l r : V.obj}

/-- Relative local basis condition on the preimage of each signed rational ray. -/
def LocalRayBasis (V : ZFCModel.{0}) (X Q g : V.obj) :=
  ∀ q, V.mem q Q → ∀ x, V.mem x X → V.mem q (V.app g x) →
    ∃ l r, V.mem l Q ∧ V.mem r Q ∧ LessQ V l r ∧ OpenTest V l r x ∧
      ∀ y, V.mem y X → OpenTest V l r y → V.mem q (V.app g y)

/-- A proper interval tag whose entire relative open interval passes
the ray test. Read the value of the graph only on its domain. -/
def RaySafe (V : ZFCModel.{0}) (X g q i : V.obj) :=
  ∃ l r, i = openPair V l r ∧ LessQ V l r ∧
    ∀ y, V.mem y X → OpenTest V l r y → ∃ u, V.atPair g y u ∧ V.mem q u

theorem dRaySafe (V : ZFCModel.{0}) (X g q i : Nat) :
    V.D (fun z => RaySafe V (z X) (z g) (z q) (z i)) := by
  unfold RaySafe openPair
  repeat' first | apply dLessQ | apply dOpenTest | apply D.some | apply D.every |
    apply D.both | apply D.imp | apply D.atom | apply D.atPair | apply lifteq |
    apply tOrdered | apply tOne | apply tIndex

theorem safe_pair_iff (mg : V.Map g X S) :
    RaySafe V X g q (openPair V l r) ↔ LessQ V l r ∧
      ∀ y, V.mem y X → OpenTest V l r y → V.mem q (V.app g y) := by
  constructor
  · rintro ⟨a,d,h,lt,all⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (ordered_inj (M := V) h).2
    refine ⟨lt,?_⟩
    intro y my test
    obtain ⟨u,edge,mem⟩ := all y my test
    rw [map_at mg edge]
    exact mem
  rintro ⟨lt,all⟩
  exact ⟨l,r,rfl,lt,fun y my test => ⟨_,(mg.2 _ my).2,all y my test⟩⟩

theorem pad_ne_open_pair (V : ZFCModel.{0}) (l r : V.obj) :
    openPad V ≠ openPair V l r :=
  fun eq => tag_neq V (ordered_inj (M := V) eq).1

def RayChoice (V : ZFCModel.{0}) (X g q i a : V.obj) :=
  (RaySafe V X g q i ∧ a = i) ∨ (¬ RaySafe V X g q i ∧ a = openPad V)

theorem dRayChoice (V : ZFCModel.{0}) (X g q i a : Nat) :
    V.D (fun z => RayChoice V (z X) (z g) (z q) (z i) (z a)) := by
  unfold RayChoice openPad
  repeat' first | apply dRaySafe | apply D.neg | apply D.either | apply D.both |
    apply lifteq | apply tOrdered | apply tEmpty | apply tIndex

theorem ray_choice_pair {a : V.obj} (sel : RayChoice V X g q i a) (mg : V.Map g X S) :
    a = openPair V l r ↔ i = openPair V l r ∧ LessQ V l r ∧
      ∀ y, V.mem y X → OpenTest V l r y → V.mem q (V.app g y) := by
  constructor
  · intro eq
    rcases sel with ⟨safe,same⟩|⟨_,pad⟩
    · have tag := same.symm.trans eq
      rw [tag] at safe
      exact ⟨tag,(safe_pair_iff mg).mp safe⟩
    exact (pad_ne_open_pair V _ _ (pad.symm.trans eq)).elim
  rintro ⟨rfl,cond⟩
  exact (sel.resolve_right (fun no => no.1 ((safe_pair_iff mg).mpr cond))).2

theorem ray_choice_unique {a d : V.obj} (sa : RayChoice V X g q i a)
    (sd : RayChoice V X g q i d) : a = d := by
  rcases sa with ⟨yes,ea⟩|⟨no,ea⟩
  · exact ea.trans (sd.resolve_right (fun b => b.1 yes)).2.symm
  exact ea.trans (sd.resolve_left (fun b => no b.1)).2.symm

theorem ray_choice_pad {a : V.obj} (sa : RayChoice V X g q (openPad V) a) :
    a = openPad V := sa.elim And.right And.right

end
end IU11122

import SharpActualEMCrossCarrier
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i j K O C E S W Q D F T a b c d U Z N P
  R n s t l p y x u : V.obj} {H : V.obj → Prop} {G : SharpEMDecoder V}

/-- The full earlier marked carrier is fixed pointwise. The variable
part still uses the original entire pair of internal tuples. -/
def sharpEMCrossVaries (V : ZFCModel.{0}) (K n s t x y : V.obj) :=
  (x = y ∧ V.mem x K) ∨ ∃ h, V.mem h n ∧ V.app s h = x ∧ V.app t h = y

def sharpEMCrossPair (V : ZFCModel.{0}) (W K n s t a b : V.obj) :=
  V.Map a V.omega W ∧ V.Map b V.omega W ∧
    ∀ h, V.mem h V.omega → sharpEMCrossVaries V K n s t (V.app a h) (V.app b h)

def sharpEMCrossFront (V : ZFCModel.{0}) (W K C T n s t : V.obj) :=
  ∀ a b, sharpEMCrossPair V W K n s t a b → ∀ c, V.mem c C → (V.atPair T c a ↔ V.atPair T c b)

theorem sharpEMCrossPair.symm (ab : sharpEMCrossPair V W K n s t a b) :
    sharpEMCrossPair V W K n t s b a := by
  refine ⟨ab.2.1,ab.1,?_⟩
  intro h hw
  rcases ab.2.2 h hw with ⟨eq,ak⟩|⟨l,ln,x,y⟩
  · exact .inl ⟨eq.symm,eq ▸ ak⟩
  · exact .inr ⟨l,ln,y,x⟩

end IU13B2.Dyadic.InternalTree.Loom

import IU13BCodeBorel

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


def Kit (M : ZFCModel.{0}) (o T : M.obj) :=
  M.isTrans T ∧ M.AtMost T o ∧ M.mem o T

def Ticket (M : ZFCModel.{0}) (o X U T : M.obj) :=
  Kit M o T ∧ ∃ a, M.mem a T ∧ ¬a = o ∧ Val M o X a U

def Good (M : ZFCModel.{0}) (o X U : M.obj) := ∃ T, Ticket M o X U T

theorem dTicket (M : ZFCModel.{0}) (o X U T : Nat) :
    M.D (fun s => Ticket M (s o) (s X) (s U) (s T)) := by
  unfold Ticket Kit
  apply ZFCModel.D.both
  · apply ZFCModel.D.both
    · sets16410
    sets16410
  repeat first | apply dVal | 
    apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.neg |
    apply ZFCModel.D.some |  apply ZFCModel.D.both

theorem good_sub (g : Good M o X U) : M.sub U X := by
  obtain ⟨_,_,_,_,_,p⟩ := g
  exact smaller p

theorem kit_add (h : Kit M M.omega T) (k : M.sub a T) :
    ∃ H, Kit M M.omega H ∧ M.sub T H ∧ M.mem a H := by
  obtain ⟨H,c,l⟩ := small_add h.2.1 a
  have sub : M.sub T H := fun _ u => (l _).mpr (.inl u)
  refine ⟨H,⟨?_,c,sub _ h.2.2⟩,sub,(l _).mpr (.inr rfl)⟩
  intro x hx y hy
  apply sub
  rcases (l _).mp hx with m|rfl
  · exact h.1 _ m _ hy
  exact k _ hy

theorem first_kit (M : ZFCModel.{0}) : ∃ H, Kit M M.omega H := by
  obtain ⟨H,c,l⟩ := small_add (M.refl_bound M.omega) M.omega
  refine ⟨H,⟨?_,c,(l _).mpr (.inr rfl)⟩⟩
  intro x hx y hy
  apply (l y).mpr
  left
  rcases (l _).mp hx with m|rfl
  · exact M.omega_ord.1 _ m _ hy
  exact hy

theorem digit (n : M.mem i M.omega) (X : M.obj) :
    ∃ U, Good M M.omega X U ∧ ∀ x, M.mem x U ↔ M.mem x X ∧ M.mem i x := by
  obtain ⟨T,h⟩ := first_kit M
  obtain ⟨U,w⟩ := total M.omega X i
  refine ⟨U,⟨T,h,i,h.1 _ h.2.2 _ n,fun k => not_self M _ (k ▸ n),w⟩,?_⟩
  exact fun _ => ⟨fun m => ⟨smaller w _ m,(leaf w n (smaller w _ m)).mp m⟩,
    fun ⟨m,l⟩ => (leaf w n m).mpr l⟩

end IU13B.ModelBT.Wadge.Projective.SyntaxTree

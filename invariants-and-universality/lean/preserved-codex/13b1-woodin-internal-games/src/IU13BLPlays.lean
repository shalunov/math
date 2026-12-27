import IU13BLCompare
import IU13BEmitOutput
import IU13BProjOpen

/-! Real-parameter normal forms using the two open matrices of the
target and the actual emission schedule of the game. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {F d P W I A D R S x y a b e u v i j Q H f z k T C : M.obj}

def Play (M : ZFCModel.{u}) (F d k R S x e u v : M.obj) :=
  ∃ a b f, real M a ∧ real M b ∧ M.Map f M.omega M.omega ∧
    (∀ n, M.mem n M.omega → Stage M e u v a b f n) ∧
    Match M F d x a b (Hit M M.omega k R) (Hit M M.omega k S)

theorem win_iff (w : words M F) (m : M.Map d F M.omega) (s : WF M F d W)
    (c : complement M (M.power M.omega) W I)
    (p : M.Product (M.power M.omega) (M.power M.omega) P) (cd : complement M P A D)
    (r : Defines M A (Hit M M.omega k R)) (t : Defines M D (Hit M M.omega k S))
    (hx : real M x) (he : real M e) (hu : real M u) (hv : real M v) :
    winII M M.omega I A x e u v ↔ Play M F d k R S x e u v := by
  have h (a b) (ha : real M a) (hb : real M b) : M.atPair D a b ↔ ¬M.atPair A a b :=
    (cd _).trans (and_iff_right ((p _).mpr ⟨a,b,ha,hb,rfl⟩))
  constructor
  · rintro ⟨a,b,⟨f,l,i,j⟩,eq⟩
    have ha : real M a := (M.laws.power_spec _ _).mpr i.1
    have hb : real M b := (M.laws.power_spec _ _).mpr j.1
    obtain ⟨g,mg,q⟩ := (output_iff he hu hv ha hb).mp ⟨f,l,i,j⟩
    exact ⟨a,b,g,ha,hb,mg,q,(match_iff w m s c r t hx ha hb (h _ _ ha hb)).mpr eq⟩
  · rintro ⟨a,b,f,ha,hb,q,z,v⟩
    exact ⟨a,b,(output_iff he hu hv ha hb).mpr ⟨f,q,z⟩,
      (match_iff w m s c r t hx ha hb (h _ _ ha hb)).mp v⟩

theorem defines_code (n : Numbering M k) (o : OpenMatrix M R)
    (r : Defines M A (matrix M R)) :
    ∃ y, real M y ∧ Defines M A (Hit M M.omega k y) := by
  obtain ⟨y,h,c⟩ := open_code n o
  refine ⟨y,h,fun a b ha hb => (r _ _ ha hb).trans ?_⟩
  exact exists_congr fun _ => and_congr_right fun u =>
    forall_congr' fun _ => imp_congr_right fun v => c _ _ _ _ ha hb u v

end IU13B.ModelBT.Wadge.Projective

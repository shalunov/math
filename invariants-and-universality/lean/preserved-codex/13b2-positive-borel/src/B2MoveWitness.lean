import B2MoveReflect
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

def initialImage (M : Presentation O) (g : Generic O S) (D : V.obj → Prop)
    (x : (extension M g).obj) := ∃ i, D i ∧ g.name i = x

variable {D : V.obj → Prop}

theorem classElementary.reflect_image (h : classElementary V.mem D (sharpLiteralConstructible V B))
    (pc : D M.carrier) (lc : D M.edges) (allp : ∀ p, V.mem p M.carrier → D p)
    (g : Generic O S) (r : Nat → (extension M g).obj) (rc : ∀ i, initialImage M g D (r i))
    (φ : Formula) (x : (extension M g).obj) (a : sharpMarkedGenericImage M g B x)
    (w : sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) (push x r) φ) :
    ∃ y, initialImage M g D y ∧
      sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) (push y r) φ := by
  unfold initialImage at rc
  choose s d m using rc
  obtain ⟨i,v,rfl⟩ := a
  have read (z) (zc : sharpLiteralConstructible V B z) :
      sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) (push (g.name z) r) φ ↔
        Seen S (sharpMarkedForces O B (push z s) φ) := by
    have e : push (g.name z) r = g.name ∘ push z s := by
      funext n
      cases n with | zero => rfl | succ j => exact (m j).symm
    erw [e]
    exact sharp_marked_actual_ordinary_truth M g (h.1 _ pc) (h.1 _ lc) _ _
      (by intro n; cases n with | zero => exact zc | succ j => exact h.1 _ (d j))
  obtain ⟨p,b,f⟩ := (read _ v).mp w
  have pv := g.valid p b
  obtain ⟨j,u,q⟩ := h.reflect_forced pc lc p pv (allp _ ((M.valid _).mpr pv)) d φ v f
  exact ⟨_,⟨j,u,rfl⟩,(read _ (h.1 _ u)).mpr ⟨p,b,q⟩⟩

theorem image_elementary (h : classElementary V.mem D (sharpLiteralConstructible V B))
    (pc : D M.carrier) (lc : D M.edges) (allp : ∀ p, V.mem p M.carrier → D p)
    (g : Generic O S) :
    classElementary (extension M g).mem (initialImage M g D) (sharpMarkedGenericImage M g B) := by
  have subset (x) (a : initialImage M g D x) : sharpMarkedGenericImage M g B x := by
    obtain ⟨i,d,rfl⟩ := a
    exact ⟨_,h.1 _ d,rfl⟩
  refine ⟨subset,?_⟩
  intro s sc φ
  induction φ generalizing s with
  | eq _ _ | mem _ _ | bot => rfl
  | imp _ _ ih jh => exact imp_congr (ih s sc) (jh s sc)
  | all φ ih =>
    have add (y) (c : initialImage M g D y) (n) : initialImage M g D (push y s n) := by
      cases n with | zero => exact c | succ j => exact sc j
    constructor
    · intro a x b
      by_contra cf
      obtain ⟨y,d,u⟩ := h.reflect_image pc lc allp g s sc (.imp φ .bot) x b cf
      exact u ((ih _ (add _ d)).mp (a y d))
    intro a y b
    exact (ih _ (add _ b)).mpr (a y (subset _ b))

end IU13B2.Dyadic.InternalTree.Loom

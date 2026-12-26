import MixedMatching
import MixedModel
/-! Graph-specific transfer to an ordinary two-valued interpretation.
A copy is an actual function on all interpreted vertices. Each reverse
neighborhood injection is read from a relation in the same interpretation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Internal
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {J K : Type u} {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel r.ord)
local notation "M" => BooleanSimpleGraph B V
variable {c d : PosetRO P}


variable {m : Mode r} {a b : PosetRO P}
variable {U D T H E x y z w R : Name (PosetRO P)}


variable {W : Point P}
namespace Model
variable (A : Model W)

def carrier (U : A.Obj) := {x : A.Obj // A.belongs x U}
def neighbors (U D x : A.Obj) := {z : A.Obj // A.belongs z U ∧ A.link D x z}

def Matches (R : A.Obj) : Prop :=
  ∀ x y z w, A.link R x y → A.link R z w → (x = z ↔ y = w)

theorem readsMap (ha : W.sees a) (h : OneOne a R) : A.Matches (A.eval R) := by
  intro i j k l
  obtain ⟨i,rfl⟩ := A.onto i
  obtain ⟨j,rfl⟩ := A.onto j
  obtain ⟨k,rfl⟩ := A.onto k
  obtain ⟨l,rfl⟩ := A.onto l
  rw [A.link_eval,A.link_eval,A.eq,A.eq]
  intro e₁ e₂
  have ht := W.meet (W.meet ha e₁) e₂
  exact ⟨fun e => W.up ((h _ (inf_le_left.trans (inf_le_left.trans inf_le_left)) _ _ _ _
      (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (inf_le_left.trans inf_le_right)).mp inf_le_right) (W.meet ht e),
    fun e => W.up ((h _ (inf_le_left.trans (inf_le_left.trans inf_le_left)) _ _ _ _
      (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (inf_le_left.trans inf_le_right)).mpr inf_le_right) (W.meet ht e)⟩

def Reverse (U D x T H y : A.Obj) : Prop :=
  ∃ (R : A.Obj) (f : A.neighbors T H y → A.neighbors U D x),
    Function.Injective f ∧ ∀ z, A.link R z.val (f z).val

theorem reverse (ha : W.sees a) (h : Back a U D x T H y R) :
    A.Reverse (A.eval U) (A.eval D) (A.eval x) (A.eval T) (A.eval H) (A.eval y) := by
  have step (z : A.neighbors (A.eval T) (A.eval H) (A.eval y)) :
      ∃ w : A.neighbors (A.eval U) (A.eval D) (A.eval x), A.link (A.eval R) z.val w.val := by
    rcases z with ⟨z,hz,he⟩
    obtain ⟨z,rfl⟩ := A.onto z
    have here : W.sees (a ⊓ adjacent T H y z) :=
      W.meet ha (W.meet ((A.member _ _).mp hz) (A.link_eval.mp he))
    obtain ⟨w,hw,hr⟩ := (h.sub (show a ⊓ adjacent T H y z ≤ a from inf_le_left)
      (same _ _) (same _ _) (same _ _) (same _ _) (same _ _)).pick (z := z) inf_le_right
    exact ⟨⟨A.eval w,(A.member _ _).mpr (W.up (hw.trans inf_le_left) here),
      A.link_eval.mpr (W.up (hw.trans inf_le_right) here)⟩,A.link_eval.mpr (W.up hr here)⟩
  choose f hf using step
  exact ⟨A.eval R,f,fun i j e => Subtype.ext ((A.readsMap ha h.1 _ _ _ _
    (hf i) (hf j)).mpr (congrArg Subtype.val e)),hf⟩

def Copy (m : Mode r) (U D T H E : A.Obj) : Prop :=
  A.Matches E ∧
  ∃ f : A.carrier U → A.carrier T, Function.Injective f ∧
    (∀ x, A.link E x.val (f x).val) ∧
    (∀ x z, A.link D x.val z.val ↔ A.link H (f x).val (f z).val) ∧
    (m.val → ∀ x, A.Reverse U D x.val T H (f x).val) ∧
    (m.iso → ∀ x z n, A.close U D n x.val z.val ↔ A.close T H n (f x).val (f z).val)

theorem evaluate (prime : W.Prime) (h : W.sees (truth m U D T H E)) :
    A.Copy m (A.eval U) (A.eval D) (A.eval T) (A.eval H) (A.eval E) := by
  let b := truth m U D T H E
  have step (x : A.carrier (A.eval U)) :
      ∃ y : A.carrier (A.eval T), A.link (A.eval E) x.val y.val := by
    rcases x with ⟨x,hx⟩
    obtain ⟨x,rfl⟩ := A.onto x
    have here : W.sees (b ⊓ mem x U) := W.meet h ((A.member _ _).mp hx)
    obtain ⟨y,hy,he⟩ := selectImage x T E (truth_total
      (show b ⊓ mem x U ≤ truth m U D T H E from inf_le_left) inf_le_right)
    exact ⟨⟨A.eval y,(A.member _ _).mpr (W.up hy here)⟩,A.link_eval.mpr (W.up he here)⟩
  choose f hf using step
  have mono := A.readsMap h (truth_inj m U D T H E)
  have check (i j k l : A.Obj) (hi : A.link (A.eval E) i j) (hk : A.link (A.eval E) k l) :
      (A.link (A.eval D) i k ↔ A.link (A.eval H) j l) ∧
      (m.iso → ∀ n, A.close (A.eval U) (A.eval D) n i k ↔
        A.close (A.eval T) (A.eval H) n j l) := by
    obtain ⟨i,rfl⟩ := A.onto i
    obtain ⟨j,rfl⟩ := A.onto j
    obtain ⟨k,rfl⟩ := A.onto k
    obtain ⟨l,rfl⟩ := A.onto l
    let e := b ⊓ mem (pair i j) E ⊓ mem (pair k l) E
    have here : W.sees e := W.meet (W.meet h (A.link_eval.mp hi)) (A.link_eval.mp hk)
    have lemma' (a : B) := truth_signs (show e ⊓ a ≤ truth m U D T H E from
      inf_le_left.trans (inf_le_left.trans inf_le_left))
      (show e ⊓ a ≤ mem (pair i j) E from inf_le_left.trans (inf_le_left.trans inf_le_right))
      (show e ⊓ a ≤ mem (pair k l) E from inf_le_left.trans inf_le_right)
    rw [A.link_eval,A.link_eval]
    refine ⟨⟨fun p => W.up ((lemma' _).1.mp inf_le_right) (W.meet here p),
      fun p => W.up ((lemma' _).1.mpr inf_le_right) (W.meet here p)⟩,?_⟩
    intro iso n
    rw [A.walk_eval prime,A.walk_eval prime]
    exact ⟨fun p => W.up (((lemma' _).2 iso n).mp inf_le_right) (W.meet here p),
      fun p => W.up (((lemma' _).2 iso n).mpr inf_le_right) (W.meet here p)⟩
  refine ⟨mono,f,fun i j e => Subtype.ext ((mono _ _ _ _ (hf i) (hf j)).mpr
    (congrArg Subtype.val e)),hf,fun i j => (check _ _ _ _ (hf i) (hf j)).1,?_,
    fun iso i j => (check _ _ _ _ (hf i) (hf j)).2 iso⟩
  intro val i
  have rev (s t : A.Obj) (he : A.link (A.eval E) s t) :
      A.Reverse (A.eval U) (A.eval D) s (A.eval T) (A.eval H) t := by
    obtain ⟨s,rfl⟩ := A.onto s
    obtain ⟨t,rfl⟩ := A.onto t
    obtain ⟨R,hR⟩ := truth_back (show b ⊓ mem (pair s t) E ≤ truth m U D T H E
      from inf_le_left) inf_le_right val
    exact A.reverse (W.meet h (A.link_eval.mp he)) hR
  exact rev _ _ (hf i)

end Model
end MixedBV.Internal
end

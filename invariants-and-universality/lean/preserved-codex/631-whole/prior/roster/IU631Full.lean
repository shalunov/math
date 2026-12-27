import IU631Patterns
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

variable {κ B W G E : M.obj} {Z : Real M}

def block (M : Model.{u}) (B t : M.obj) := asN M (read M B t)
def point (M : Model.{u}) (G B t : M.obj) (x : Real M) :=
  M.ordered (cls (row M G (block M B t) x)) t
def AllPairs (M : Model.{u}) (κ y : M.obj) :=
  ∃ (a : M.obj) (x : Real M), M.mem a κ ∧ y = M.ordered (cls x) a
def Area (M : Model.{u}) (κ E G B y : M.obj) :=
  ∃ (a : M.obj) (x : Real M), M.mem a κ ∧ y = point M G B (read M E a) x
def Moves (M : Model.{u}) (κ E G B t : M.obj) :=
  ∃ (a : M.obj) (x : Real M), M.mem a κ ∧
    t = M.ordered (M.ordered (cls x) a) (point M G B (read M E a) x)

/-- E is the internal graph from all tags onto the retained tags. -/
def TagEmbedding (M : Model.{u}) (κ E : M.obj) :=
  (∀ t, M.mem t E ↔ ∃ a, M.mem a κ ∧ t = M.ordered a (read M E a)) ∧
  (∀ a, M.mem a κ → M.mem (read M E a) κ) ∧
  ∀ a c, M.mem a κ → M.mem c κ → read M E a = read M E c → a = c

def Bijection (M : Model.{u}) (P A H : M.obj) :=
  (∀ t, M.mem t H → ∃ x y, M.mem x P ∧ M.mem y A ∧ t = M.ordered x y) ∧
  (∀ x, M.mem x P → ∃ y, M.mem (M.ordered x y) H ∧
    ∀ v, M.mem (M.ordered x v) H → v = y) ∧
  (∀ y, M.mem y A → ∃ x, M.mem (M.ordered x y) H ∧
    ∀ u, M.mem (M.ordered u y) H → u = x)

theorem boxArea (e : TagEmbedding M κ E) (G B : M.obj) :
    ∃ P A H, (∀ t, M.mem t P ↔ AllPairs M κ t) ∧
    (∀ t, M.mem t A ↔ Area M κ E G B t) ∧
    (∀ t, M.mem t H ↔ Moves M κ E G B t) ∧ M.sub A P := by
  obtain ⟨q,hq⟩ := quotientSet M
  let C := bound M q κ
  have pair (x : Real M) (t) (ht : M.mem t κ) : M.mem (M.ordered (cls x) t) C :=
    insidePair ((hq _).mpr ⟨_,rfl⟩) ht
  have dp : D (base M) (AllPairs M κ) := by unfold AllPairs; roster
  have da : D (base M) (Area M κ E G B) := by
    unfold Area point block
    repeat' first | with_reducible apply rowV | word1
  have dh : D (base M) (Moves M κ E G B) := by
    unfold Moves point block
    repeat' first | with_reducible apply rowV | word1
  obtain ⟨P,ep⟩ := sep C dp
  obtain ⟨A,ea⟩ := sep C da
  obtain ⟨H,eh⟩ := sep (bound M C C) dh
  have p (t) : M.mem t P ↔ AllPairs M κ t := by
    rw [ep]
    exact ⟨And.right,fun h => ⟨by obtain ⟨a,x,u,rfl⟩ := h; exact pair x a u,h⟩⟩
  have a (t) : M.mem t A ↔ Area M κ E G B t := by
    rw [ea]
    exact ⟨And.right,fun h => ⟨by obtain ⟨a,x,u,rfl⟩ := h; exact pair _ _ (e.2.1 a u),h⟩⟩
  refine ⟨P,A,H,p,a,?_,?_⟩
  · intro t
    rw [eh]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨v,x,u,rfl⟩ := h
    exact insidePair (pair _ _ u) (pair _ _ (e.2.1 _ u))
  · intro t ht
    obtain ⟨v,x,u,rfl⟩ := (a _).mp ht
    exact (p _).mpr ⟨_,_,e.2.1 _ u,rfl⟩

theorem fullArea (e : TagEmbedding M κ E) (u : Joint M κ B W Z G) :
    ∃ P A, (∀ t, M.mem t P ↔ AllPairs M κ t) ∧
      (∀ t, M.mem t A ↔ Area M κ E G B t) ∧ M.sub A P ∧ ∃ H, Bijection M P A H := by
  obtain ⟨P,A,H,p,a,h,sub⟩ := boxArea e G B
  refine ⟨P,A,p,a,sub,H,?_,?_,?_⟩
  · intro t ht
    obtain ⟨k,x,hk,rfl⟩ := (h _).mp ht
    exact ⟨_,_,(p _).mpr ⟨k,x,hk,rfl⟩,(a _).mpr ⟨k,x,hk,rfl⟩,rfl⟩
  · intro t ht
    obtain ⟨k,x,hk,rfl⟩ := (p _).mp ht
    refine ⟨_,(h _).mpr ⟨k,x,hk,rfl⟩,?_⟩
    intro v hv
    obtain ⟨l,y,_,eq⟩ := (h _).mp hv
    obtain ⟨ep,ev⟩ := op_inj (M:=M) eq
    obtain ⟨c,rfl⟩ := op_inj (M:=M) ep
    have r := (reduction u (block M B (read M E k)) x y).mpr ((clsEq _ _).mp c)
    rw [ev,point,point,(clsEq _ _).mpr r]
  · intro t ht
    obtain ⟨k,x,hk,rfl⟩ := (a _).mp ht
    refine ⟨_,(h _).mpr ⟨k,x,hk,rfl⟩,?_⟩
    intro v hv
    obtain ⟨l,y,hl,eq⟩ := (h _).mp hv
    obtain ⟨ev,ep⟩ := op_inj (M:=M) eq
    obtain ⟨c,f⟩ := op_inj (M:=M) ep
    have kl := e.2.2 _ _ hk hl f
    subst l
    have r := (reduction u (block M B (read M E k)) x y).mp ((clsEq _ _).mp c)
    rw [ev,(clsEq _ _).mpr r]

end IU631FO

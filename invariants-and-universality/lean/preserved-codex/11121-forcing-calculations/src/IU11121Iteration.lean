import IU11121Tree
import IU11121Truth

/-! Countable-support segment construction over the actual ground objects.
Coordinates are names in the earlier forcing, not elements of an external
copy of the iterand. This construction is relative to earlier orders and
iterand names. Existence of a correct recursive system is separate. -/
open IU16410 Set
namespace IU11121.Forcing
variable {M : Sets.{0}}

def Club (M : Sets.{0}) (κ c : M.obj) : Prop :=
  M.sub c κ ∧ (∀ i, M.mem i κ → ∃ j, M.mem j c ∧ M.mem i j) ∧
    ∀ i, M.mem i κ → i ≠ M.empty →
      (∀ j, M.mem j i → ∃ z, M.mem z c ∧ M.mem z i ∧ M.mem j z) → M.mem i c

def Split (M : Sets.{0}) (Z : M.obj) : Prop :=
  M.sub Z M.omegaTwo ∧ (∀ i, M.mem i Z → M.Cofinality M.omegaOne i) ∧
    ∀ c, Club M M.omegaTwo c →
      (∃ i, M.mem i c ∧ M.mem i Z) ∧
      (∃ j, M.mem j c ∧ M.Cofinality M.omegaOne j ∧ ¬ M.mem j Z)

open scoped Classical in
noncomputable def kind (M : Sets.{0}) (Z i : M.obj) : Measured.Kind :=
  if M.mem i Z then .random else .star

theorem both_stages (Z : M.obj) (h : Split M Z) (c : M.obj) (hc : Club M M.omegaTwo c) :
    (∃ i, M.mem i c ∧ M.Cofinality M.omegaOne i ∧ kind M Z i = .random) ∧
    (∃ j, M.mem j c ∧ M.Cofinality M.omegaOne j ∧ kind M Z j = .star) := by
  obtain ⟨⟨i,hi,zi⟩,⟨j,hj,cf,zj⟩⟩ := h.2.2 c hc
  exact ⟨⟨i,hi,h.2.1 i zi,by simp [kind,zi]⟩,⟨j,hj,cf,by simp [kind,zj]⟩⟩

def IsPair {V : Type} (e : V → V → Prop) (p x y : V) :=
  ∀ z, e z p ↔ z = x ∨ z = y

def HasEdge {V : Type} (e : V → V → Prop) (rel x y : V) : Prop :=
  ∃ z a b, e z rel ∧ IsPair e z a b ∧ IsPair e a x x ∧ IsPair e b x y

structure Stage (M : Sets.{0}) where
  forcing : Order M
  carrier : M.obj
  relation : M.obj
  reflexive : ∀ (G : Set M.obj) (h : Generic forcing G) x,
    h.mem x (h.name carrier) → HasEdge h.mem (h.name relation) x x
  transitive : ∀ (G : Set M.obj) (h : Generic forcing G) x y z,
    HasEdge h.mem (h.name relation) x y → HasEdge h.mem (h.name relation) y z →
      HasEdge h.mem (h.name relation) x z

/-- Countable partial maps with a literal internal ground restriction. -/
def Prefix (M : Sets.{0}) (p i r : M.obj) :=
  ∀ t, M.mem t r ↔ M.mem t p ∧ ∃ j v, M.mem j i ∧ t = M.ordered j v

def Dom (M : Sets.{0}) (p i : M.obj) := ∃ t, M.atPair p i t

variable (st : M.obj → Stage M) (α : M.obj)

def Condition (p : M.obj) : Prop :=
  (∃ s r, M.sub s α ∧ M.AtMost s M.omega ∧ M.Map p s r) ∧
    ∀ i, M.mem i α → ∃ u, Prefix M p i u ∧ (st i).forcing.valid u ∧
      (Dom M p i → ∀ G (h : Generic (st i).forcing G), u ∈ G →
        h.mem (h.name (M.app p i)) (h.name (st i).carrier))

def Extension (p q : M.obj) : Prop :=
  (∀ i, Dom M q i → Dom M p i) ∧
    ∀ i, M.mem i α → ∀ u v, Prefix M p i u → Prefix M q i v →
      Refines (st i).forcing u v ∧ (Dom M q i →
        ∀ G (h : Generic (st i).forcing G), u ∈ G →
          HasEdge h.mem (h.name (st i).relation) (h.name (M.app p i)) (h.name (M.app q i)))

theorem unique_prefix (laws : M.ZFC) {p i x y : M.obj} (u : Prefix M p i x)
    (v : Prefix M p i y) : x = y :=
  laws.ext x y (fun t => (u t).trans (v t).symm)

def segment (laws : M.ZFC) : Order M where
  valid := Condition st α
  below := Extension st α
  refl := by
    intro p hp
    refine ⟨fun _ h => h,?_⟩
    intro i hi u v hu hv
    obtain ⟨w,hw,valid,carrier⟩ := hp.2 i hi
    obtain rfl := unique_prefix laws hw hu
    obtain rfl := unique_prefix laws hu hv
    exact ⟨self valid,fun d G h m => (st i).reflexive G h _ (carrier d G h m)⟩
  trans := by
    intro p q r _ hq _ pq qr
    refine ⟨fun i m => pq.1 i (qr.1 i m),?_⟩
    intro i hi u v hu hv
    obtain ⟨w,hw,_⟩ := hq.2 i hi
    obtain ⟨a,b⟩ := pq.2 i hi u w hu hw
    obtain ⟨c,d⟩ := qr.2 i hi w v hw hv
    exact ⟨a.trans c,fun m G h g => (st i).transitive G h _ _ _
      (b (qr.1 i m) G h g) (d m G h (h.weaker u g w a))⟩

theorem segment_semantics [Countable M.obj] (laws : M.ZFC) {p : M.obj}
    (hp : Condition st α p) :
    ∃ G, p ∈ G ∧ ∃ h : Generic (segment st α laws) G,
      (∀ s φ, Formula.holds h.mem (h.name ∘ s) φ ↔ Seen G (Forces (segment st α laws) s φ)) ∧
      ∀ d, (∀ q, Condition st α q → ∃ r, M.mem r d ∧ Condition st α r ∧ Extension st α r q) →
        ∃ t ∈ G, M.mem t d := by
  obtain ⟨G,h,m⟩ := generate (segment st α laws) hp
  refine ⟨G,m,h,h.truth,?_⟩
  intro d dense
  apply h.meets
  intro q v
  obtain ⟨r,mr,c,l⟩ := dense q v
  exact ⟨r,mr,c,v,l⟩

#print axioms segment_semantics
end IU11121.Forcing

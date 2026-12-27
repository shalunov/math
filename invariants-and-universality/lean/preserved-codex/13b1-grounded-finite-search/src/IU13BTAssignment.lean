import IU13BTFrames

/-! The enumeration used below comes from the actual first condition.
At stage i, the first i entries must agree through i on labels whenever
their inputs still match at the chosen width. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}
variable {k : ℕ}

abbrev Enum := ℕ → C × C

def graphSeq (e : Enum) := seqCode fun i => pair (tape (e i).1) (tape (e i).2)
def Lists (e : Enum) (a : Assignment) :=
  ∀ x y, a.val x = some y ↔ ∃ i, (e i).1 = x ∧ (e i).2 = y

theorem listed {a : Assignment} (h : Enumerated M (graph a)) :
    ∃ e, Lists e a ∧ graphSeq e ∈ M := by
  obtain ⟨f,m,t⟩ := h
  have entry (i) : ∃ z : C × C, f i = pair (tape z.1) (tape z.2) := by
    have l : f i ∈ graph a := by rw [← t]; exact mem_range.mpr ⟨i,rfl⟩
    obtain ⟨z,k⟩ := mem_range.mp l
    exact ⟨_,k.symm⟩
  choose e he using entry
  refine ⟨e,fun x y => ?_,?_⟩
  · rw [← mem_graph,← t,mem_range]
    exact exists_congr fun i => by rw [he,pair_inj,tape_inj.eq_iff,tape_inj.eq_iff]
  · unfold graphSeq
    rwa [← funext he]

def Check (e : Enum) (i : ℕ) (f : Frame k) :=
  ∀ j, ∀ l < i, Same f.d (f.x j) (e l).1 → Same i (f.y j) (e l).2

def Distinct (M k R : Z) :=
  Each M k R fun i x _ => Each M k R fun j y _ => x = y → i = j

def Aligns (M E k i d R : Z) :=
  Each M k R fun _ x y => ∀ l ∈ i, ∃ u ∈ M, ∃ v ∈ M,
    pair l (pair u v) ∈ E ∧ (Match d x u → Match i y v)

theorem distinct_iff (P : InternalForcing M) {x y : Vec k} (m : rows x y ∈ M) :
    Distinct M (digit k) (rows x y) ↔ Function.Injective x := by
  rw [Distinct,each_iff P m]
  simp only [each_iff P m,tape_inj.eq_iff,digit_inj.eq_iff,← Fin.ext_iff]
  exact ⟨fun l _ _ => l _ _,fun l _ _ h => l h⟩

theorem aligns_iff (P : InternalForcing M) {e : Enum} (me : graphSeq e ∈ M)
    {f : Frame k} (m : rows f.x f.y ∈ M) {i : ℕ} :
    Aligns M (graphSeq e) (digit k) (digit i) (digit f.d) (rows f.x f.y) ↔ Check e i f := by
  rw [Aligns,each_iff P m]
  constructor
  · intro h j l hl
    obtain ⟨u,_,v,_,r,q⟩ := h j _ (inside.mpr hl)
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ((seqCode_iff _ l _).mp r)
    rwa [match_digits,match_digits] at q
  · intro h j z hz
    obtain ⟨l,hl,rfl⟩ := (digit_mem i z).mp hz
    have p : pair (digit l) (pair (tape (e l).1) (tape (e l).2)) ∈ graphSeq e :=
      (seqCode_iff _ _ _).mpr rfl
    obtain ⟨a,b⟩ := parts P (parts P (P.down me p)).2
    refine ⟨_,a,_,b,p,?_⟩
    rw [match_digits,match_digits]
    exact h _ _ hl

namespace Expr
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A

def distinct (k R : Tm) := each k R fun i x _ =>
  each k R fun j y _ => implies (equal x y) (equal i j)

def aligns (e k i d R : Tm) := each k R fun _ x y =>
  Ab i fun l => exm fun u => exm fun v =>
    both (member (op l (op u v)) e)
      (implies (Tables.Syntax.fits d x u) (Tables.Syntax.fits i y v))

end Expr

end IU13B.Search

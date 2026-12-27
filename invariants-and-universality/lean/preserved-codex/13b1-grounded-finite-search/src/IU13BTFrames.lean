import IU13BTSerial

/-! The alphabet of finite digit approximations. A letter is a width
and a vector of exactly k pairs of subsets of that width. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}

variable {k : ℕ}
abbrev Vec (k : ℕ) := Fin k → C

def rows (x y : Vec k) := tab k fun j => pair (tape (x j)) (tape (y j))

theorem row_at (x y : Vec k) (j : Fin k) (p q : Z) :
    pair (digit j.val) (pair p q) ∈ rows x y ↔ p = tape (x j) ∧ q = tape (y j) := by
  rw [rows,tab_at,pair_inj]

theorem rows_mem (s : Ground) {x y : Vec k}
    (m : ∀ j, tape (x j) ∈ s.M) (l : ∀ j, tape (y j) ∈ s.M) : rows x y ∈ s.M :=
  tab_mem s fun j => (s.B.checkFragment s.P).pair (m j) (l j)

structure Frame (k : ℕ) where
  d : ℕ
  x : Vec k
  y : Vec k
  xsub : ∀ j, tape (x j) ⊆ digit d
  ysub : ∀ j, tape (y j) ⊆ digit d

def Frame.key (f : Frame k) := pair (digit f.d) (rows f.x f.y)

theorem key_inj : Function.Injective (@Frame.key k) := by
  rintro ⟨a,x,y,m,n⟩ ⟨b,u,v,r,t⟩ e
  obtain ⟨l,h⟩ := pair_inj.mp e
  have eq : rows x y = rows u v := h
  have g (j : Fin k) := (row_at u v j (tape (x j)) (tape (y j))).mp
    (eq ▸ (row_at x y j _ _).mpr ⟨rfl,rfl⟩)
  have X : x = u := funext fun i => tape_inj (g i).1
  have Y : y = v := funext fun i => tape_inj (g i).2
  have D : a = b := digit_inj l
  subst b u v
  rfl

def clip (d : ℕ) (x : C) : C := fun j => if j < d then x j else false
theorem clip_same (d : ℕ) (x : C) : Same d (clip d x) x :=
  fun _ l => ite_eq_left l

theorem clip_sub (d : ℕ) (x : C) : tape (clip d x) ⊆ digit d := by
  intro z h
  obtain ⟨i,rfl⟩ := mem_range.mp h
  have t : clip d x i.val = true := i.property
  exact inside.mpr (by by_contra l; simp [clip,l] at t)

def approx (d : ℕ) (x y : Vec k) : Frame k :=
  ⟨d,clip d ∘ x,clip d ∘ y,fun _ => clip_sub _ _,fun _ => clip_sub _ _⟩

def pool (X : Z) : Z := ZFSet.sep (fun u => Finite ↥u) (powerset X)

theorem pool_iff {X u : Z} : u ∈ pool X ↔ u ⊆ X ∧ Finite ↥u := by
  rw [pool,mem_sep,mem_powerset]

theorem pool_mem {X : Z} (fp : FinitePowers M) (m : X ∈ M) : pool X ∈ M := by
  obtain ⟨Y,h,k⟩ := fp X m
  rwa [show pool X = Y from ZFSet.ext fun z => pool_iff.trans (k z).symm]

def pairs : Z := prod (pool omegaSet) (pool omegaSet)
def alphabet : Z := prod omegaSet (pool (prod omegaSet pairs))

theorem small_field {d : ℕ} {x : C} (h : tape x ⊆ digit d) : tape x ∈ pool omegaSet := by
  have he : Finite ↥(digit d) := by
    let f : Fin d → ↥(digit d) := fun j => ⟨_,inside.mpr j.isLt⟩
    apply Finite.of_surjective f
    rintro ⟨z,m⟩
    obtain ⟨i,l,rfl⟩ := (digit_mem _ _).mp m
    exact ⟨⟨i,l⟩,rfl⟩
  have small : Finite ↥(tape x) := Finite.of_injective
    (fun z : ↥(tape x) => (⟨z.val,h z.property⟩ : ↥(digit d)))
    (fun _ _ e => Subtype.ext (congrArg (fun j : ↥(digit d) => j.val) e))
  exact pool_iff.mpr ⟨tape_subset x,small⟩

theorem fields (f : Frame k) (j : Fin k) :
    pair (tape (f.x j)) (tape (f.y j)) ∈ pairs :=
  pair_mem_prod.mpr ⟨small_field (f.xsub j),small_field (f.ysub j)⟩

theorem in_alphabet (f : Frame k) : f.key ∈ alphabet :=
  pair_mem_prod.mpr ⟨mem_omegaSet _,pool_iff.mpr (tab_bound (fields f))⟩

theorem banks (s : Ground) (sep : Separates s.M) :
    pairs ∈ s.M ∧ alphabet ∈ s.M ∧ pool (prod omegaSet alphabet) ∈ s.M := by
  have fp := finite_powers s.P s.B s.U (finite_clause (P := s.P) s.B sep)
  have b := s.B.checkFragment s.P
  have h := pool_mem fp s.U.omega_mem
  have p : pairs ∈ s.M := b.prod h h
  have a : alphabet ∈ s.M := b.prod s.U.omega_mem (pool_mem fp (b.prod s.U.omega_mem p))
  exact ⟨p,a,pool_mem fp (b.prod s.U.omega_mem a)⟩

theorem row_parts (P : InternalForcing M) {x y : Vec k}
    (m : rows x y ∈ M) (j : Fin k) : tape (x j) ∈ M ∧ tape (y j) ∈ M :=
  parts P (parts P (P.down m ((row_at x y j _ _).mpr ⟨rfl,rfl⟩))).2

def Each (M k R : Z) (p : Z → Z → Z → Prop) :=
  ∀ i ∈ k, ∀ x ∈ M, ∀ y ∈ M, pair i (pair x y) ∈ R → p i x y

theorem each_iff (P : InternalForcing M) {x y : Vec k} (m : rows x y ∈ M)
    {p : Z → Z → Z → Prop} :
    Each M (digit k) (rows x y) p ↔ ∀ j : Fin k, p (digit j.val) (tape (x j)) (tape (y j)) := by
  constructor
  · intro h j
    obtain ⟨a,b⟩ := row_parts P m j
    exact h _ (inside.mpr j.isLt) _ a _ b ((row_at x y j _ _).mpr ⟨rfl,rfl⟩)
  · intro h i l a _ b _ e
    obtain ⟨n,r,rfl⟩ := (digit_mem _ _).mp l
    obtain ⟨rfl,rfl⟩ := (row_at x y ⟨n,r⟩ _ _).mp e
    exact h ⟨n,r⟩

def Shape (M k d R : Z) :=
  Vector pairs k R ∧ Each M k R (fun _ x y => Sub x d ∧ Sub y d)

theorem shape_iff (P : InternalForcing M) {R : Z} (m : R ∈ M) {d : ℕ} :
    Shape M (digit k) (digit d) R ↔ ∃ f : Frame k, pair (digit d) R = f.key := by
  constructor
  · rintro ⟨h,l⟩
    obtain ⟨v,g,rfl⟩ := vector_iff.mp h
    have xy (j : Fin k) : ∃ x y : C, v j = pair (tape x) (tape y) := by
      obtain ⟨a,t,b,u,e⟩ := mem_prod.mp (g j)
      obtain ⟨x,rfl⟩ := subset_tape (pool_iff.mp t).1
      obtain ⟨y,rfl⟩ := subset_tape (pool_iff.mp u).1
      exact ⟨_,_,e⟩
    choose x y e using xy
    have eq : tab k v = rows x y := congrArg (tab k) (funext e)
    rw [eq] at m l ⊢
    have sub := (each_iff P m).mp l
    exact ⟨⟨d,x,y,fun j => sub_iff.mp (sub j).1,fun j => sub_iff.mp (sub j).2⟩,rfl⟩
  · rintro ⟨f,e⟩
    obtain ⟨h,rfl⟩ := pair_inj.mp e
    rw [h]
    exact ⟨vector_iff.mpr ⟨_,fields f,rfl⟩,
      (each_iff P m).mpr fun j => ⟨sub_iff.mpr (f.xsub j),sub_iff.mpr (f.ysub j)⟩⟩

namespace Expr
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A

def each (k R : Tm) (p : Tm → Tm → Tm → Fm) : Fm :=
  Ab k fun i => allm fun x => allm fun y =>
    implies (member (op i (op x y)) R) (p i x y)

def shape (X k d R : Tm) : Fm :=
  both (vector X k R) (each k R fun _ x y => both (sub x d) (sub y d))

end Expr

end IU13B.Search

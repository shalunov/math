import IU13BTLevels

/-! Coherence uses the overlap of each pair of windows. Widths need not
be the same at consecutive stages. The i-th width is greater than i. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}
variable {k n : ℕ}

def Together (f t : Frame k) :=
  ∀ j, ∀ m < f.d, m < t.d → f.x j m = t.x j m ∧ f.y j m = t.y j m

def Overlap (M k z t : Z) :=
  ∃ d ∈ M, ∃ R ∈ M, ∃ l ∈ M, ∃ U ∈ M, z = pair d R ∧ t = pair l U ∧
    Each M k R fun j x y => ∃ u ∈ M, ∃ v ∈ M, pair j (pair u v) ∈ U ∧
      ∀ m ∈ d, m ∈ l → ((m ∈ x ↔ m ∈ u) ∧ (m ∈ y ↔ m ∈ v))

theorem overlap_iff (P : InternalForcing M) {f t : Frame k} (mf : f.key ∈ M)
    (mt : t.key ∈ M) :
    Overlap M (digit k) f.key t.key ↔ Together f t := by
  obtain ⟨md,mr⟩ := parts P mf
  obtain ⟨ml,mu⟩ := parts P mt
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,a,b,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp a
    obtain ⟨rfl,rfl⟩ := pair_inj.mp b
    intro j i l r
    obtain ⟨u,_,v,_,e,w⟩ := (each_iff P mr).mp h j
    obtain ⟨rfl,rfl⟩ := (row_at _ _ j _ _).mp e
    have g := w _ (inside.mpr l) (inside.mpr r)
    simp only [mem_tape] at g
    exact ⟨Bool.eq_iff_iff.mpr g.1,Bool.eq_iff_iff.mpr g.2⟩
  · intro h
    refine ⟨_,md,_,mr,_,ml,_,mu,rfl,rfl,(each_iff P mr).mpr ?_⟩
    intro j
    obtain ⟨a,b⟩ := row_parts P mu j
    refine ⟨_,a,_,b,(row_at _ _ j _ _).mpr ⟨rfl,rfl⟩,?_⟩
    intro z hz r
    obtain ⟨i,l,rfl⟩ := (digit_mem _ _).mp hz
    obtain ⟨u,v⟩ := h j i l (inside.mp r)
    simp only [mem_tape,u,v,and_self,iff_self]

def Valid (a : Assignment) (e : Enum) (v : ℕ → Second) (s : Stem) (f : Fin n → Frame k) :=
  (∀ i, Good a e v s i.val (f i)) ∧ ∀ i j, Together (f i) (f j)

def Pass (M D s k n u : Z) :=
  Vector alphabet n u ∧
    ∀ i ∈ n, ∀ z ∈ alphabet, pair i z ∈ u →
      pair s (pair k (pair i z)) ∈ D ∧
        ∀ j ∈ n, ∀ t ∈ alphabet, pair j t ∈ u → Overlap M k z t

theorem pass_iff (P : InternalForcing M) (ma : alphabet ∈ M)
    {a : Assignment} {e : Enum} {v : ℕ → Second} {D u : Z}
    (l : Levels a e v D) (s : Stem) (k n : ℕ) :
    Pass M D (idOf s) (digit k) (digit n) u ↔
      ∃ f : Fin n → Frame k, u = tab n (Frame.key ∘ f) ∧ Valid a e v s f := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨g,m,rfl⟩ := vector_iff.mp w
    have step (i : Fin n) := h _ (inside.mpr i.isLt) _ (m i) ((tab_at g i _).mpr rfl)
    choose f eq ok using fun i : Fin n => (l s k i.val (g i)).mp (step i).1
    refine ⟨_,congrArg (tab n) (funext eq),ok,fun i j => ?_⟩
    have t := (step i).2 _ (inside.mpr j.isLt) _ (m j) ((tab_at g j _).mpr rfl)
    rw [eq i,eq j] at t
    exact (overlap_iff P (P.down ma (in_alphabet (f i)))
      (P.down ma (in_alphabet (f j)))).mp t
  · rintro ⟨f,rfl,g,b⟩
    refine ⟨vector_iff.mpr ⟨_,fun j => in_alphabet (f j),rfl⟩,?_⟩
    intro i _ z _ h
    obtain ⟨p,rfl,rfl⟩ := tab_entry.mp h
    refine ⟨(l _ _ _ _).mpr ⟨_,rfl,g p⟩,?_⟩
    intro j _ t _ m
    obtain ⟨q,rfl,rfl⟩ := tab_entry.mp m
    exact (overlap_iff P (P.down ma (in_alphabet (f p)))
      (P.down ma (in_alphabet (f q)))).mpr (b p q)

namespace Expr
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A

def overlap (k z t : Tm) :=
  exm fun d => exm fun R => exm fun l => exm fun U =>
    both (equal z (op d R)) (both (equal t (op l U))
      (each k R fun j x y => exm fun u => exm fun v =>
        both (member (op j (op u v)) U)
          (Ab d fun m => implies (member m l)
            (both (equiv (member m x) (member m u)) (equiv (member m y) (member m v))))))

def pass (A D s k n u : Tm) :=
  both (vector A n u) (Ab n fun i => Ab A fun z => implies (member (op i z) u)
    (both (member (op s (op k (op i z))) D)
      (Ab n fun j => Ab A fun t => implies (member (op j t) u) (overlap k z t))))

end Expr

end IU13B.Search

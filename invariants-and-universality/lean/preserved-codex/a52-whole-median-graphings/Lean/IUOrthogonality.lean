import IUSeparated
/-!
The cover argument for changing graphs. We store complete equivalences
for the auxiliary covers. Saturate each new color by the corresponding
old equivalence. For each nearby pair, a split in a new cover can be
charged to a distinct old split. No uniform stage dimension is needed.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}

namespace CountSplits

variable {d k r : ℕ} {x y z : X}

def together (G : SimpleGraph X) (r : ℕ) (U : Fin d → Set X) (x y : X) :=
  ∀ i, (x ∉ U i ∧ y ∉ U i) ∨ F G r (U i) x y

theorem equiv (U : Fin d → Set X) : Equivalence (together G r U) := by
  refine ⟨?_,?_,?_⟩
  · intro x i
    by_cases e : x ∈ U i
    · exact .inr (.start e)
    · exact .inl ⟨e,e⟩
  · intro x y h i
    exact (h i).elim (fun e => .inl e.symm) (fun e => .inr e.symm)
  · intro x y z h g i
    rcases h i with a|a <;> rcases g i with b|b
    · exact .inl ⟨a.1,b.2⟩
    · exact (a.2 b.left).elim
    · exact (b.1 a.right).elim
    · exact .inr (a.trans b)

theorem bounded {U : Fin d → Set X} (cov : ∀ x, ∃ i, x ∈ U i)
    (bd : ∀ i, ∃ b, Bound G r (U i) b) :
    ∃ b, ∀ x y, together G r U x y → Near G b x y := by
  choose a ha using bd
  refine ⟨univ.sup a,fun x y h => ?_⟩
  obtain ⟨i,hi⟩ := cov x
  exact near_mono (ha i ((h i).resolve_left (fun e => e.1 hi))) (le_sup (f:=a) (mem_univ i))

def separates (U : Set X) (x y : X) := (x ∈ U ∧ y ∉ U) ∨ (x ∉ U ∧ y ∈ U)

theorem witness {U : Fin d → Set X} (l : Near G r x y) (s : ¬together G r U x y) :
    ∃ i, separates (U i) x y := by
  by_contra! hn
  apply s
  intro i
  by_cases a : x ∈ U i
  · have b : y ∈ U i := by_contradiction (fun e => hn i (.inl ⟨a,e⟩))
    exact .inr (.step (.start a) l b)
  · exact .inl ⟨a,fun b => hn i (.inr ⟨a,b⟩)⟩

def pad (R : X → X → Prop) (U : Set X) := {x | ∃ y, R x y ∧ y ∈ U}

theorem consume {R : X → X → Prop} {U : Set X} (e : Equivalence R)
    (s : separates (pad R U) x y) : ¬ R x y := by
  intro h
  rcases s with ⟨⟨v,l,u⟩,q⟩|⟨q,v,l,u⟩
  · exact q ⟨v,e.trans (e.symm h) l,u⟩
  · exact q ⟨v,e.trans h l,u⟩

theorem expand {R : X → X → Prop} {U : Set X} (e : Equivalence R)
    (bd : ∀ x y, R x y → Near G r x y)
    (s : separates (pad R U) x y) (l : Near G r x y) :
    (∃ v ∈ U, Near G (r+r) x v) ∧ ∃ w ∉ U, Near G (r+r) x w := by
  rcases s with ⟨⟨v,q,u⟩,t⟩|⟨t,v,q,u⟩
  · exact ⟨⟨v,u,near_mono (bd _ _ q) (by omega)⟩,
      y,fun a => t ⟨y,e.refl y,a⟩,near_mono l (by omega)⟩
  · exact ⟨⟨v,u,near_add l (bd _ _ q)⟩,x,fun a => t ⟨x,e.refl x,a⟩,near_self _ _ _⟩

theorem unique {R : X → X → Prop} (e : Equivalence R)
    (bd : ∀ x y, R x y → Near G r x y) (l : Near G r x y)
    {U : ℕ → Set X} (sep : Sep G r U) {i j : ℕ}
    (s : separates (pad R (U i)) x y) (t : separates (pad R (U j)) x y) : i = j := by
  have dis (a b : ℕ) (ha : separates (pad R (U a)) x y)
      (hb : separates (pad R (U b)) x y) (h : a < b) : False := by
    obtain ⟨v,hv,n⟩ := (expand e bd ha l).1
    obtain ⟨⟨w,hw,m⟩,z,hz,p⟩ := expand e bd hb l
    rcases sep h hv with c|c
    · exact hz (c z (near_mono (near_add (near_symm n) p) (by omega)))
    · exact c w (near_mono (near_add (near_symm n) m) (by omega)) hw
  exact le_antisymm (le_of_not_gt (dis _ _ t s)) (le_of_not_gt (dis _ _ s t))

def splits (R : Fin d → X → X → Prop) (x y : X) := univ.filter (fun i => ¬ R i x y)

def after (G : SimpleGraph X) (r : ℕ) (R : Fin d → X → X → Prop)
    (U : Fin d → ℕ → Set X) (j : Fin k) :=
  together G r (fun i => pad (R i) (U i j.val))

theorem cost {R : Fin d → X → X → Prop} (eq : ∀ i, Equivalence (R i))
    (bd : ∀ i x y, R i x y → Near G r x y)
    {U : Fin d → ℕ → Set X} (sep : ∀ i, Sep G r (U i)) (l : Near G r x y) (k : ℕ) :
    (splits (after (k:=k) G r R U) x y).card ≤ (splits R x y).card := by
  let J := splits (after (k:=k) G r R U) x y
  have t (j : ↥J) : ∃ i, separates (pad (R i) (U i j.val.val)) x y :=
    witness l (mem_filter.mp j.property).2
  choose f hf using t
  have inj : Function.Injective f := by
    intro a b h
    have r' := hf b
    rw [← h] at r'
    exact Subtype.ext (Fin.ext (unique (eq _) (bd _) l (sep _) (hf a) r'))
  have sub : J.attach.image f ⊆ splits R x y := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,consume (eq _) (hf a)⟩
  have q := card_le_card sub
  rwa [card_image_of_injective _ inj,card_attach] at q

end CountSplits
end IUMedian

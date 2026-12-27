import IU13BTCoherence

/-! One tree with a common empty root and one header per stem and arity.
All nonempty nodes have one length and one indexed vector of letters. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}

def tag (s : Stem) (k : ℕ) := pair (idOf s) (digit k)

def node (s : Stem) (k n : ℕ) (w : Fin n → Z) := pair (tag s k) (pair (digit n) (tab n w))

def Tree (a : Assignment) (e : Enum) (v : ℕ → Second) (T : Z) :=
  ∀ z, z ∈ T ↔ z = ∅ ∨ ∃ (s : Stem) (k n : ℕ) (f : Fin n → Frame k),
    z = node s k n (Frame.key ∘ f) ∧ Valid a e v s f

namespace Expr
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A
def tree : Formula :=
  (fun (N A D W L z : Tm) => Eb N fun s => Eb N fun k => Eb N fun n => Eb W fun u =>
    both (equal z (op (op s k) (op n u))) (both (Eb N fun w => member (op w s) L)
      (pass A D s k n u)))
    (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) (bound 5) 6

theorem tree_ok : tree.Scoped 6 := by decide
end Expr

variable {g : Ground} {a : Assignment} {e : Enum} {v : ℕ → Second} {T : Z}

theorem tree_mem (l : Inputs g a e v) (sep : Separates g.M) (rep : Replaces g.M) :
    ∃ T ∈ g.M, Tree a e v T := by
  obtain ⟨D,md,step⟩ := levels_mem l sep rep
  obtain ⟨_,ma,mw⟩ := banks g sep
  have ml := (all_tables g sep rep).1
  have n := g.U.omega_mem
  have b := g.B.checkFragment g.P
  let W := pool (prod omegaSet alphabet)
  have cv : Params g.M [lengths,W,D,alphabet,omegaSet] :=
    cons (cons (cons (cons (cons (by simp [Params]) n) ma) md) mw) ml
  have box := b.prod (b.prod n n) (b.prod n mw)
  have cut' : DecisionFormula.Separate g.M (prod (prod omegaSet omegaSet) (prod omegaSet W))
      (fun z => ∃ s ∈ omegaSet, ∃ k ∈ omegaSet, ∃ j ∈ omegaSet, ∃ u ∈ W,
        z = pair (pair s k) (pair j u) ∧ (∃ w ∈ omegaSet, pair w s ∈ lengths) ∧
          Pass g.M D s k j u) :=
    cut g.P g.B sep _ cv _ Expr.tree_ok box
  obtain ⟨R,mr,r⟩ := cut'
  have empty : (∅ : Z) ∈ g.M := by simpa [digit] using g.nat 0
  refine ⟨_,b.union (b.singleton empty) mr,fun z => ?_⟩
  rw [mem_union,mem_singleton]
  apply or_congr Iff.rfl
  constructor
  · intro h
    obtain ⟨s,_,k,hk,j,hj,u,_,rfl,⟨w,_,y⟩,p⟩ := ((r _ (g.P.down mr h)).mp h).2
    obtain ⟨t,b'⟩ := mem_range.mp y
    obtain ⟨_,rfl⟩ := pair_inj.mp b'
    obtain ⟨k,rfl⟩ := mem_range.mp hk
    obtain ⟨j,rfl⟩ := mem_range.mp hj
    obtain ⟨f,rfl,m⟩ := (pass_iff g.P ma step t k j).mp p
    exact ⟨_,_,_,f,rfl,m⟩
  · rintro ⟨s,k,j,f,rfl,m⟩
    have h := pool_iff.mpr (tab_bound (u := Frame.key ∘ f) fun t => in_alphabet (f t))
    have y := pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨mem_omegaSet (number s),mem_omegaSet k⟩,
      pair_mem_prod.mpr ⟨mem_omegaSet j,h⟩⟩
    have w : width s.len ∈ omegaSet := by rw [width_eq]; exact mem_omegaSet _
    exact (r _ (g.P.down box y)).mpr ⟨y,_,mem_omegaSet _,_,mem_omegaSet _,_,mem_omegaSet _,
      _,h,rfl,⟨_,w,mem_range.mpr ⟨s,rfl⟩⟩,(pass_iff g.P ma step s k j).mpr ⟨_,rfl,m⟩⟩

theorem pair_ne (x y : Z) : pair x y ≠ ∅ := by
  intro h
  have k : ({x} : Z) ∈ pair x y := mem_insert _ _
  rw [h] at k
  exact notMem_empty _ k

theorem tab_inj (n : ℕ) : Function.Injective (tab n) := by
  intro f u h
  funext i
  exact (tab_at u i _).mp (by rw [← h]; exact (tab_at f i _).mpr rfl)

theorem node_iff (tree : Tree a e v T) (s : Stem) (k n : ℕ) (w : Fin n → Z) :
    node s k n w ∈ T ↔ ∃ f : Fin n → Frame k, w = Frame.key ∘ f ∧ Valid a e v s f := by
  rw [tree,or_iff_right (show node s k n w ≠ ∅ from pair_ne _ _)]
  constructor
  · rintro ⟨t,l,m,f,h,r⟩
    obtain ⟨u,y⟩ := pair_inj.mp h
    obtain ⟨d,b⟩ := pair_inj.mp u
    obtain ⟨i,j⟩ := pair_inj.mp y
    have q : s = t := id_inj d
    have p : k = l := digit_inj b
    have z : n = m := digit_inj i
    subst t l m
    exact ⟨_,tab_inj _ j,r⟩
  · rintro ⟨f,rfl,r⟩
    exact ⟨_,_,_,f,rfl,r⟩

theorem truncate (tree : Tree a e v T) {s : Stem} {k n : ℕ} {w : Fin n → Z}
    (h : node s k n w ∈ T) {m : ℕ} (l : m ≤ n) :
    node s k m (w ∘ Fin.castLE l) ∈ T := by
  obtain ⟨f,rfl,p,q⟩ := (node_iff tree s k n w).mp h
  exact (node_iff tree _ _ _ _).mpr ⟨f ∘ Fin.castLE l,rfl,
    fun i => p (Fin.castLE l i),fun i j => q _ _⟩

end IU13B.Search

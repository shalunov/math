import Catalog824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)
universe v
variable {N : Sets.{v}} (j : Inner N M)

include h in
theorem catalog_exists : ∃ C, catalog M C := by
  obtain ⟨X,v⟩ := finite_level h
  let q := someQ (someQ (both (ord 2 1 0) (someQ (both (F.treeF 4 0) (cell 0 2 1)))))
  obtain ⟨C,g⟩ := h.separation q (fun _ => M.omega) (prodBound M M.omega X)
  have f : ∀ i c, M.atPair C i c ↔ ∃ D, syntaxTree M D ∧ M.atPair D i c := by
    intro i c
    have z := fun a b d => F.tree_ok h (push d (push b (push a (push (M.ordered i c)
      fun _ => M.omega)))) 4 0 rfl
    rw [Sets.atPair,g]
    simp only [q,some_ok,both_ok,ord_ok _ h,z,cell_ok _ h,push]
    constructor
    · rintro ⟨_,a,b,e,v⟩
      obtain ⟨rfl,rfl⟩ := h.ordered_inj e
      exact v
    · rintro ⟨D,t,u⟩
      exact ⟨bounded_pair h (t _ _ u).1 (bounded_syntax h v t i c u),i,c,rfl,D,t,u⟩
  have k : syntaxTree M C := by
    intro i c m
    obtain ⟨D,d,u⟩ := (f _ _).mp m
    obtain ⟨n,l,a,b,r,z⟩ := d i c u
    exact ⟨n,l,a,b,r,promote (C := D) (fun i c y => (f i c).mpr ⟨_,d,y⟩) z⟩
  refine ⟨C,k,?_⟩
  intro n l a b nn u
  obtain ⟨D,e⟩ := Rank.adj h C n (node M l a b)
  have j : extendsTree M C D := fun _ _ m => (e ..).mpr (.inl m)
  refine (f ..).mpr ⟨D,?_,(e ..).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro i c m
  rcases (e ..).mp m with t|⟨rfl,rfl⟩
  · obtain ⟨r,x,y,z,w,o⟩ := k i c t
    exact ⟨r,x,y,z,w,promote j o⟩
  · exact ⟨nn,l,a,b,rfl,promote j u⟩

theorem number_up (n : Nat) : j.i (number N n) = number M n := by
  induction n with
  | zero => exact j.empty
  | succ n ih => rw [number,number,j.succ,ih]
theorem node_up (k a b : N.obj) :
    j.i (node N k a b) = node M (j.i k) (j.i a) (j.i b) := by rw [node,node,j.ordered,j.ordered]
theorem both_back {C : N.obj} {x y : M.obj} (u : M.atPair (j.i C) x y) :
    ∃ a b, N.atPair C a b ∧ j.i a = x ∧ j.i b = y := by
  have m : M.mem x (M.sUnion (M.sUnion (j.i C))) :=
    (j.outside.union_spec ..).mpr ⟨M.pair x y,(j.outside.union_spec ..).mpr
      ⟨_,u,(j.outside.pair_spec ..).mpr (.inr rfl)⟩,(j.outside.pair_spec ..).mpr (.inl rfl)⟩
  rw [← j.union,← j.union] at m
  obtain ⟨a,_,rfl⟩ := j.unpack m
  obtain ⟨b,t,rfl⟩ := j.unpair u
  exact ⟨a,b,t,rfl,rfl⟩

theorem lower_up (C n c : N.obj) : below M (j.i C) (j.i n) (j.i c) ↔ below N C n c := by
  constructor
  · rintro ⟨i,m,e⟩
    obtain ⟨a,t,rfl⟩ := j.unpack m
    exact ⟨_,t,(j.at_pair ..).mp e⟩
  · exact fun ⟨i,m,e⟩ => ⟨_,(j.mem ..).mpr m,(j.at_pair ..).mpr e⟩

theorem legal_up (C n k a b : N.obj) :
    legal M (j.i C) (j.i n) (j.i k) (j.i a) (j.i b) ↔ legal N C n k a b := by
  simp only [legal,atom,← number_up j,j.eq_iff,j.nat_iff,lower_up j]

theorem tree_up {C : N.obj} (e : syntaxTree N C) : syntaxTree M (j.i C) := by
  intro n c m
  obtain ⟨i,l,t,rfl,rfl⟩ := both_back j m
  obtain ⟨ni,k,a,b,rfl,g⟩ := e i l t
  exact ⟨(j.nat_iff _).mpr ni,_,_,_,node_up j k a b,(legal_up j ..).mpr g⟩
end Brief824.Relative

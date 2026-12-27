import OrdinalName824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

def unordered (M : Sets.{u}) (a b i : M.obj) := index M a b i ∨ index M b a i
def pack (M : Sets.{u}) (a b i : M.obj) :=
  ∃ j k, unordered M a a j ∧ unordered M a b k ∧ unordered M j k i

namespace F
def idxF (a b i : Nat) := both (triF a b) (both (Rank.F.ordinal i)
  (someQ (someQ (someQ (both (frameF 2 1) (both (ord 0 (a+3) (b+3))
    (both (.mem 0 2) (Rank.F.val 2 1 0 (i+3)))))))))
def unorderedF (a b i : Nat) := either (idxF a b i) (idxF b a i)
def packF (a b i : Nat) := someQ (someQ (both (unorderedF (a+2) (a+2) 1)
  (both (unorderedF (a+2) (b+2) 0) (unorderedF 1 0 (i+2)))))
include h
theorem idx_ok (v : Nat → M.obj) (a b i : Nat) :
    (idxF a b i).holds M.mem v ↔ index M (v a) (v b) (v i) := by
  simp only [idxF,both_ok,tri_ok _,Rank.F.ordinal_ok _,some_ok,frame_ok h _,ord_ok _ h,
    mem_ok,Rank.F.val_ok h _,push,index]
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun x => exists_congr fun y => ?_))
  constructor
  · rintro ⟨_,g,rfl,u⟩
    exact ⟨g,u⟩
  · exact fun z => ⟨_,z.1,rfl,z.2⟩

theorem pack_ok (v : Nat → M.obj) (a b i : Nat) :
    (packF a b i).holds M.mem v ↔ pack M (v a) (v b) (v i) := by
  simp only [packF,some_ok,both_ok,unorderedF,either_ok,idx_ok h _,push,pack,unordered]
end F

variable {a b c d i : M.obj}
theorem un_ord (u : unordered M a b i) : M.Ordinal i :=
  u.elim (fun t => t.2.1) (fun t => t.2.1)
theorem pack_ord (u : pack M a b i) : M.Ordinal i := by
  obtain ⟨_,_,_,_,t⟩ := u
  exact un_ord t

include h
theorem un_exists (o : M.Ordinal a) (r : M.Ordinal b) : ∃ i, unordered M a b i := by
  rcases h.compare o r with rfl|e|e
  · obtain ⟨i,t⟩ := index_exists h ⟨o,.inl rfl⟩
    exact ⟨i,.inl t⟩
  · obtain ⟨i,t⟩ := index_exists h ⟨r,.inr e⟩
    exact ⟨i,.inr t⟩
  · obtain ⟨i,t⟩ := index_exists h ⟨o,.inr e⟩
    exact ⟨i,.inl t⟩

theorem pack_exists (o : M.Ordinal a) (r : M.Ordinal b) : ∃ i, pack M a b i := by
  obtain ⟨j,u⟩ := un_exists h o o
  obtain ⟨k,v⟩ := un_exists h o r
  obtain ⟨i,t⟩ := un_exists h (un_ord u) (un_ord v)
  exact ⟨i,j,k,u,v,t⟩

theorem un_eq (u : unordered M a b i) (v : unordered M c d i) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases u with u|u <;> rcases v with v|v
  · exact .inl (index_injective h u v)
  · exact .inr (index_injective h u v)
  · exact .inr (index_injective h u v).symm
  · exact .inl (index_injective h u v).symm

theorem pack_inj (u : pack M a b i) (v : pack M c d i) : a = c ∧ b = d := by
  obtain ⟨j,k,y,w,t⟩ := u
  obtain ⟨l,m,z,r,s⟩ := v
  rcases un_eq h t s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have e := un_eq h y z
    have f := un_eq h w r
    grind
  · have e := un_eq h y r
    have f := un_eq h w z
    grind
end Brief824.Relative

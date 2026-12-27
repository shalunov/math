import Route824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

def blank (M : Sets.{u}) : Wire M := fun _ _ => False
include h in
theorem blank_in : RelIn M (blank M) :=
  ⟨M.empty,fun _ _ => ⟨fun e => h.empty_spec _ e,False.elim⟩⟩

include h
theorem x_code :
    ∃ p, code M p ∧ ∀ x y, real M x → real M y → ∀ i : O M,
      (eval M p x y i.val ↔ onBit M x i) := by
  let L : Lists M := ⟨Eq,blank M,blank M,blank M,Eq⟩
  have s : stored L := ⟨diag h,blank_in h,blank_in h,blank_in h,diag h⟩
  have v : valid L := by
    refine ⟨?_,fun i => ⟨i,rfl,fun _ e => Eq.symm e⟩⟩
    intro S sub ne
    obtain ⟨k,t⟩ := h.inhabited_of_ne ne
    exact ⟨⟨_,sub _ t⟩,t,fun _ _ e => e.elim id id⟩
  obtain ⟨p,cp,a⟩ := compile h s v
  refine ⟨p,cp,?_⟩
  intro x y rx ry i
  obtain ⟨⟨V,u,t⟩,e⟩ := a _ _ rx ry
  have b : Holds M V i ↔ onBit M x i := by
    rw [u.2]
    simp [L,clause,blank]
  rw [← e,← b]
  constructor
  · rintro ⟨U,u',k,g,m⟩
    change i = k at g
    rw [t U u',← g] at m
    exact m
  · exact fun z => ⟨V,u,i,rfl,z⟩

theorem yy_code {q : M.obj} (cq : code M q) :
    ∃ p, code M p ∧ ∀ x y, real M x → real M y → ∀ i : O M,
      (eval M p x y i.val ↔ eval M q y y i.val) := by
  obtain ⟨v,u,e⟩ := one_input h cq
  let L := decode h v
  let R : Lists M := ⟨L.Y,L.X,L.pos,L.neg,L.out⟩
  obtain ⟨sx,sy,r⟩ := stored_decode h u.1.1.1
  have s : stored R := ⟨sy,sx,r⟩
  have t : valid R := u.1.1.2
  obtain ⟨p,cp,b⟩ := compile h s t
  refine ⟨p,cp,?_⟩
  intro x y rx ry i
  rw [← (b _ _ rx ry).2,← e _ ry x]
  unfold accepts
  apply exists_congr
  intro V
  refine and_congr (and_congr Iff.rfl (forall_congr' fun k => iff_congr Iff.rfl ?_)) Iff.rfl
  change clause R x y (Holds M V) k ↔ clause L y x (Holds M V) k
  simp only [clause,R]
  grind
end Brief824.Game

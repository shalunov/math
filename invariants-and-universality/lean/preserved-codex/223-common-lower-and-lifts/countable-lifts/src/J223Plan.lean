import J223Stable
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Path
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

structure Plan (M : Model.{u}) where
  I : M.obj
  J : M.obj
  p : M.obj
  e : M.obj
  a : M.obj
  H : M.obj
  supp : M.obj
  L : M.obj
  q : M.obj
  e' : M.obj
  R : M.obj
  hp : Emb M I p
  he : Emb M J e
  hq : Emb M L q
  he' : Emb M J e'
  family : Family M I J H
  reads : Supports M I J a H supp
  lift : Lift M I J a H L R

namespace Plan

variable (P : Plan M)

def tag (j : M.obj) := slot M P.e j
def pos (j i : M.obj) := addr M P.p (P.tag j) i
def suppAt (j : M.obj) := read M P.supp j
def out (j r : M.obj) := Output M P.I P.a (read M P.H j) (copy M P.I P.p (P.tag j) r)
def clean (j r : M.obj) := Stable M P.I (P.suppAt j) P.a (read M P.H j)
  (copy M P.I P.p (P.tag j) r)

def used (x : M.obj) := ∃ j, M.mem j P.J ∧ ∃ i, M.mem i (P.suppAt j) ∧ x = P.pos j i
def mask (n : N M) := pick M.empty (fun F => ∀ x, M.mem x F ↔
  M.mem x M.omega ∧ (P.used x → lo (asN M x) < n))

theorem mask_spec (n : N M) (x : M.obj) : M.mem x (P.mask n) ↔
    M.mem x M.omega ∧ (P.used x → lo (asN M x) < n) := by
  obtain ⟨F,d⟩ := sep M.omega (p:=fun x => P.used x → lo (asN M x) < n)
    (by unfold used pos suppAt addr tag slot; cp223)
  rw [mask,pick_spec d (fun _ e => M.ext _ _ fun z => (e z).trans (d z).symm)]
  exact d x

theorem mask_sub (n : N M) : M.sub (P.mask n) M.omega :=
  fun _ h => ((P.mask_spec _ _).mp h).1

theorem mono (h : m ≤ n) : M.sub (P.mask m) (P.mask n) :=
  fun _ u => (P.mask_spec _ _).mpr (let v := (P.mask_spec _ _).mp u
    ⟨v.1,fun a => tll (v.2 a) h⟩)

theorem address (j i : M.obj) : lo (asN M (P.pos j i)) = P.tag j := by
  rw [pos,addr,asN_v,lo_cp]

theorem prior (h : P.tag j < n) (i : M.obj) : M.mem (P.pos j i) (P.mask n) :=
  (P.mask_spec _ _).mpr ⟨N.ok _,fun _ => (P.address _ _).symm ▸ h⟩

theorem future (hj : M.mem j P.J) (hi : M.mem i (P.suppAt j)) :
    ¬ M.mem (P.pos j i) (P.mask (P.tag j)) := by
  intro h
  have a := ((P.mask_spec _ _).mp h).2 ⟨j,hj,i,hi,rfl⟩
  rw [P.address] at a
  exact ir _ a

theorem tag_eq (hj : M.mem j P.J) (hk : M.mem k P.J) (h : P.tag j = P.tag k) : j = k :=
  slot_inj P.he hj hk h

theorem newly (h : M.mem i (P.mask (S n))) (k : ¬ M.mem i (P.mask n)) :
    ∃ j, M.mem j P.J ∧ P.tag j = n ∧ ∃ y, M.mem y (P.suppAt j) ∧ i = P.pos j y := by
  obtain ⟨b,a⟩ := (P.mask_spec _ _).mp h
  have u : P.used i := byContradiction (fun s => k ((P.mask_spec _ _).mpr ⟨b,fun z => (s z).elim⟩))
  have v : lo (asN M i) = n := (ltS.mp (a u)).resolve_right
    (fun d => k ((P.mask_spec _ _).mpr ⟨b,fun _ => d⟩))
  obtain ⟨j,hj,y,hy,rfl⟩ := u
  exact ⟨j,hj,(P.address _ _).symm.trans v,y,hy,rfl⟩

theorem clean_ae (sec : Sections M) (hj : M.mem j P.J) :
    Typical M M.omega (P.clean j) :=
  pull (into_copy P.hp (P.tag j))
    (stable sec ⟨P.p,P.hp⟩ (P.family _ hj) (P.reads.2 _ hj))

theorem clean_all (ad : AD M) (sec : Sections M) :
    Typical M M.omega (fun r => ∀ j, M.mem j P.J → P.clean j r) := by
  apply simultaneous_of_ad ad (countable_omega M) (J:=P.J) ⟨P.e,P.he⟩ P.clean
  · unfold clean Stable Exact X row Output suppAt tag slot; cp223
  exact fun _ hj => P.clean_ae sec hj

theorem out_eq (h : P.clean j r) (u : P.clean j t)
    (s : ∀ i, M.mem i (P.suppAt j) → row M r (P.pos j i) = row M t (P.pos j i)) :
    P.out j r = P.out j t := by
  apply stable_eq (M:=M) ⟨P.p,P.hp⟩ h u
  intro i hi
  have hi' := ((h.1 i).mp hi).1
  unfold copy
  rw [sel_at (vaddr _ _ _) _ hi',sel_at (vaddr _ _ _) _ hi']
  exact s _ hi

theorem maskD {n : Γ → N M} (a : Num A n) :
    V A (fun x => P.mask (n x)) := by
  apply V.pick (r:=fun x F => ∀ y, M.mem y F ↔ M.mem y M.omega ∧
    (P.used y → lo (asN M y) < n x)) (V.const _)
  unfold used pos suppAt addr tag slot
  cp223

end Plan
end IU223FO.Path

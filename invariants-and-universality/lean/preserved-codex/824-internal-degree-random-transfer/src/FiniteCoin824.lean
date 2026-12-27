import RelativeDegree824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

def finite (M : Sets.{u}) (S : M.obj) := ∃ k, nat M k ∧ M.Equinum k S
def finiteF (w S : Nat) := someQ (both (.mem 0 (w+1)) (sizeEq 0 (S+1)))
include h
theorem finite_ok (v : Nat → M.obj) (w S : Nat) (a : v w = M.omega) :
    (finiteF w S).holds M.mem v ↔ finite M (v S) := by
  simp only [finiteF,some_ok,both_ok,sizeEq_ok h,mem_ok,push,a,finite,nat]

theorem finite_empty : finite M M.empty := by
  have e (x : M.obj) := h.empty_spec x
  exact ⟨_,h.zero_nat,M.empty,⟨fun x m => False.elim (e x m),fun x m => False.elim (e x m)⟩,
    fun x _ a => False.elim (e x a),fun x a => False.elim (e x a)⟩

theorem insert_finite {S : M.obj} (m : finite M S) (a : M.obj) :
    ∃ D, finite M D ∧ ∀ x, M.mem x D ↔ M.mem x S ∨ x = a := by
  by_cases e : M.mem a S
  · exact ⟨S,m,fun _ => ⟨Or.inl,fun r => r.elim id fun u => u.symm ▸ e⟩⟩
  obtain ⟨k,nk,t⟩ := m
  exact ⟨_,⟨_,h.succ_nat nk,Address.extend h t e⟩,h.add_iff S a⟩

theorem finite_pairs {k T R : M.obj} (nk : nat M k)
    (r : ∀ i, M.mem i k → ∃ a b, M.mem a T ∧ M.mem b T ∧
      ∀ t, M.mem t T → (M.atPair R i t ↔ t = a ∨ t = b))
    (u : ∀ t, M.mem t T → ∃ i, M.mem i k ∧ M.atPair R i t) : finite M T := by
  let P := fun i => M.mem i (M.succ k) → ∃ S, finite M S ∧
    ∀ x, M.mem x S ↔ M.mem x T ∧ ∃ j, M.mem j i ∧ M.atPair R j x
  have v : ∀ i, nat M i → P i := by
    let f := Formula.imp (.mem 0 1) (someQ (both (finiteF 3 0) (.all (equiv (.mem 0 1)
      (both (.mem 0 5) (someQ (both (.mem 0 3) (cell 7 0 1))))))))
    refine h.omega_induction P f (push (M.succ k) (push M.omega (push T fun _ => R))) ?_ ?_ ?_
    · intro i
      have e := fun S => finite_ok h (push S (push i
        (push (M.succ k) (push M.omega (push T fun _ => R))))) 3 0 rfl
      simp only [P,f,imp_ok,mem_ok,some_ok,both_ok,e,all_ok,equiv_ok,cell_ok _ h,push]
    · intro _
      exact ⟨_,finite_empty h,fun _ => iff_of_false (h.empty_spec _)
        (fun ⟨_,_,e,_⟩ => h.empty_spec _ e)⟩
    · intro i ni v' b
      have ik := (h.step_le nk ni).mp b
      obtain ⟨S,c,l⟩ := v' ((h.succ_iff ..).mpr (.inr ik))
      obtain ⟨x,y,m,n,o⟩ := r i ik
      obtain ⟨A,d,w⟩ := insert_finite h c x
      obtain ⟨B,g,z⟩ := insert_finite h d y
      refine ⟨B,g,?_⟩
      intro p
      rw [z,w,l]
      constructor
      · rintro ((⟨a,j,t,e⟩|rfl)|rfl)
        · exact ⟨a,j,(h.succ_iff ..).mpr (.inr t),e⟩
        · exact ⟨m,i,(h.succ_iff ..).mpr (.inl rfl),(o _ m).mpr (.inl rfl)⟩
        · exact ⟨n,i,(h.succ_iff ..).mpr (.inl rfl),(o _ n).mpr (.inr rfl)⟩
      · rintro ⟨a,j,t,e⟩
        rcases (h.succ_iff ..).mp t with rfl|p'
        · exact ((o _ a).mp e).elim (fun b' => .inl (.inr b')) Or.inr
        · exact .inl (.inl ⟨a,_,p',e⟩)
  obtain ⟨S,t,e⟩ := v k nk ((h.succ_iff ..).mpr (.inl rfl))
  exact (h.ext S T fun x => (e x).trans ⟨And.left,fun s => ⟨s,u x s⟩⟩) ▸ t
end Brief824.Degree

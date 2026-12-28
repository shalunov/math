import IUProfiles
/-!
One common normalization of all the profiles is obtained by a finite
energy minimization. Simultaneous pushes are monotone and preserve
the total on every ideal, so they preserve all earlier estimates.
-/
noncomputable section
open scoped Classical
open Finset MedianCore.Chains
namespace IUMedian.Thin
variable {I : Type*} [PartialOrder I] {P A : Finset I} {d n : ℕ} {h k : I}

variable {Q J : Finset I} {M : ℕ} {U : Finset I → I → ℕ}

def push (M : ℕ) (h k : I) (u : I → ℕ) (i : I) :=
  if i = h then min M (u h + u k) else if i = k then u h + u k - M else u i

def degree (Q : Finset I) (h : I) := (Q.filter (· < h)).card

omit [PartialOrder I] in
theorem pair {f g : I → ℕ} (hh : h ∈ Q) (hk : k ∈ Q) (ne : h ≠ k)
    (e : ∀ i ∈ Q, i ≠ h → i ≠ k → f i = g i) :
    (∑ i ∈ Q, f i) + g h + g k = (∑ i ∈ Q, g i) + f h + f k := by
  have t : ∑ i ∈ (Q.erase h).erase k, f i = ∑ i ∈ (Q.erase h).erase k, g i := by
    refine sum_congr rfl (fun i hi => ?_)
    obtain ⟨l,u⟩ := mem_erase.mp hi
    exact e i (mem_of_mem_erase u) (mem_erase.mp u).1 l
  have x := mem_erase.mpr ⟨ne.symm,hk⟩
  have a := add_sum_erase _ f x
  have b := add_sum_erase _ g x
  have c := add_sum_erase _ f hh
  have d' := add_sum_erase _ g hh
  omega

omit [PartialOrder I] in
theorem push_total (M : ℕ) (hh : h ∈ Q) (hk : k ∈ Q) (ne : h ≠ k) (u : I → ℕ) :
    ∑ i ∈ Q, push M h k u i = ∑ i ∈ Q, u i := by
  have t := pair (f:=push M h k u) (g:=u) hh hk ne
    (fun _ _ x y => by simp [push,x,y])
  simp only [push,ite_true,ite_eq_right ne.symm] at t ⊢
  omega

theorem push_ok (hp : Profile P d n Q U) (hh : h ∈ Q) (hk : k ∈ Q) (l : h < k) :
    Profile P d n Q (fun J => push ((L d + 1)^n) h k (U J)) := by
  refine ⟨hp.sub, ?_, ?_, ?_, ?_, ?_,hp.back⟩
  · intro J hj i hi
    have := hp.cap _ hj h hh
    have := hp.cap _ hj k hk
    have := hp.cap _ hj i hi
    unfold push
    split_ifs <;> omega
  · intro J hj i hi z
    unfold push
    split
    next e =>
      subst i
      have z' : k ∉ J := fun t => z (hj.2.2 _ t h (hp.sub hh) l.le)
      rw [hp.zero _ hj h hh z, hp.zero _ hj k hk z']
      simp
    split
    next e =>
      subst i
      have := hp.cap J hj h hh
      rw [hp.zero _ hj k hk z]
      omega
    exact hp.zero J hj i hi z
  · intro J K hj hk' s i hi
    have e := hp.mono J K hj hk' s
    have := e h hh
    have := e k hk
    have := e i hi
    unfold push
    split_ifs <;> omega
  · intro J K hj hk' s
    rw [push_total _ hh hk l.ne, push_total _ hh hk l.ne]
    exact hp.lip J K hj hk' s
  · intro J hj
    rw [push_total _ hh hk l.ne]
    exact hp.rich J hj

def energy (Q : Finset I) (u : I → ℕ) := ∑ i ∈ Q, degree Q i * u i

theorem push_energy (u : I → ℕ) (cap : u h ≤ M) (hh : h ∈ Q)
    (hk : k ∈ Q) (l : h < k) :
    energy Q (push M h k u) ≤ energy Q u ∧
    (u h < M → 0 < u k → energy Q (push M h k u) < energy Q u) := by
  let t := min (M - u h) (u k)
  have a : push M h k u h = u h + t := by simp only [push,ite_true,t]; omega
  have b : u k = push M h k u k + t := by
    simp only [push,ite_eq_right l.ne.symm,ite_true,t]; omega
  have eq := pair (f:=fun i => degree Q i * push M h k u i)
    (g:=fun i => degree Q i * u i) hh hk l.ne (fun i _ x y => by simp [push,x,y])
  change energy Q (push M h k u) + degree Q h * u h + degree Q k * u k =
    energy Q u + degree Q h * push M h k u h + degree Q k * push M h k u k at eq
  have a' := congrArg (fun j => degree Q h * j) a
  have b' := congrArg (fun j => degree Q k * j) b
  simp only [mul_add] at a' b'
  have z : degree Q h < degree Q k := degree_inc hh l
  constructor
  · have := Nat.mul_le_mul_right t z.le
    omega
  · intro e j
    have pos : 0 < t := lt_min (Nat.sub_pos_of_lt e) j
    have := Nat.mul_lt_mul_of_pos_right z pos
    omega

def Tight (P : Finset I) (d n : ℕ) (Q : Finset I) (U : Finset I → I → ℕ) :=
  ∀ J, Ideal P d J → ∀ h ∈ Q, ∀ k ∈ Q, h < k → 0 < U J k → U J h = (L d+1)^n

theorem normalize (hp : Profile P d n Q U) :
    ∃ W, Profile P d n Q W ∧ Tight P d n Q W := by
  let S := P.powerset.filter (Ideal P d)
  let E (V : Finset I → I → ℕ) := ∑ J ∈ S, energy Q (V J)
  have a : ∃ t : ℕ, ∃ W, Profile P d n Q W ∧ E W = t := ⟨E U,U,hp,rfl⟩
  obtain ⟨W,hw,em⟩ := Nat.find_spec a
  refine ⟨W,hw,?_⟩
  intro J hj h hh k hk l pos
  by_contra ne
  have lt := lt_of_le_of_ne (hw.cap _ hj _ hh) ne
  let V := fun A => push ((L d + 1)^n) h k (W A)
  have t : E V < E W := by
    apply sum_lt_sum
    · intro A ha
      exact (push_energy _ (hw.cap A (mem_filter.mp ha).2 h hh) hh hk l).1
    · exact ⟨J,mem_filter.mpr ⟨mem_powerset.mpr hj.1,hj⟩,
        (push_energy _ (hw.cap J hj h hh) hh hk l).2 lt pos⟩
  exact t.not_ge (em.trans_le (Nat.find_min' a ⟨V,push_ok hw hh hk l,rfl⟩))

end IUMedian.Thin

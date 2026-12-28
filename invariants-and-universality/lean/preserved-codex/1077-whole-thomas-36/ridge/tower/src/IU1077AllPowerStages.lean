import IU1077PowerReady
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

include h in
/-- The same primitive root works for all protected sets. A large
enough prime exponent can be selected after seeing the ball. -/
theorem protected_stage {u : Seed} (e : ¬ IsOfFinOrder (L.π u)) :
    ∃ v : Seed, L.π u ∈ zpowers (L.π v) ∧
      ∀ R : ℕ, ∃ N : ℕ, ∀ b : ℕ, N < 2*b+1 → Nat.Prime (2*b+1) →
      let M := power L u v b
      Eligible M ∧ keeps L M (seedWords.ball R) ∧ PrimeTorsion M ∧
      orderOf (M.π u) = 2*b+1 ∧ Kazhdan M.Q := by
  obtain ⟨v,_,a,k,r⟩ := power_radius h e
  obtain ⟨s,l⟩ := power_ready h e a
  refine ⟨v,k,?_⟩
  intro R
  obtain ⟨n,t⟩ := r R
  refine ⟨n+s,?_⟩
  intro b big hp
  obtain ⟨_,ka,_,_,pr⟩ := t b (by omega) hp
  obtain ⟨ready,ax,o⟩ := l _ (by omega) hp ⟨b,rfl⟩
  exact ⟨ready,pr,ax,o,ka⟩

include h in
theorem no_power_stop (R : ℕ) (u : Seed) : ¬ PowerStop L R u := by
  rintro ⟨e,stop⟩
  obtain ⟨v,m,z⟩ := protected_stage h e
  obtain ⟨N,k⟩ := z R
  obtain ⟨p,np,hp⟩ := Nat.exists_infinite_primes (N+3)
  obtain ⟨b,rfl⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨j,s,_⟩ := k b (by omega) hp
  exact stop v b ⟨1,by decide,by rw [pow_one]; exact m⟩ ⟨j,s⟩

theorem power_request (r : Reached L) (u : Seed) {F : Set Seed} (fin : F.Finite) :
    ∃ M : Stage, Reached M ∧ L.N ≤ M.N ∧ keeps L M F ∧ answered M (.inl u) ∧
      Taken L (.inl u) M ∧ Listed M ∧ Kazhdan M.Q := by
  by_cases e : IsOfFinOrder (L.π u)
  · exact ⟨L,r,le_rfl,fun _ _ _ _ j => j,e,.inl ⟨e,rfl⟩,r.listed,stage_property _⟩
  obtain ⟨v,m,z⟩ := protected_stage r.ready e
  obtain ⟨R,_,sub⟩ := seedWords.finite_request fin 0
  obtain ⟨N,k⟩ := z R
  obtain ⟨p,np,hp⟩ := Nat.exists_infinite_primes (N+3)
  obtain ⟨b,rfl⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨j,s,_,_,ka⟩ := k b (by omega) hp
  have root : ∃ i : ℕ, 0 < i ∧ (L.π u)^i ∈ zpowers (L.π v) :=
    ⟨1,by decide,by rw [pow_one]; exact m⟩
  have re := Reached.odd r e root j
  exact ⟨_,re,L.le_add _,fun _ hx _ hy => s _ (sub hx) _ (sub hy),
    L.odd_torsion u v (2*b+1) (Nat.succ_pos _) (fun _ => root),
    .inr ⟨e,v,b,root,rfl⟩,re.listed,ka⟩

theorem forcing_failure (bad : ¬ KazhdanExists) :
    ∃ L : Stage, Listed L ∧ Reached L ∧ Eligible L ∧ Kazhdan L.Q ∧
      ∃ (R : ℕ) (H : Subgroup Seed), ForceStop L R H ∧
        Infinite (H.map L.π) ∧ ¬ IsCyclic (H.map L.π) := by
  obtain ⟨M,a,b,c,d,n,p|q⟩ := finite_failure bad
  · obtain ⟨u,t⟩ := p
    exact (no_power_stop c n u t).elim
  exact ⟨M,a,b,c,d,n,q⟩

end
end IU1077.Cap.Filling

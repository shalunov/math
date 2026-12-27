import IU863Plancherel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


variable {s t : Real M} {p q : N M}
def Peak (m : N M) (s : Real M) (p : N M) :=
  (∃ i, i < m ∧ bit s i = 1 ∧ hi i = p) ∧
  ∀ i, i < m → bit s i = 1 → hi i ≤ p
def Tagged (m : N M) (s : Real M) (j : N M) :=
  ∃ p, Peak m s p ∧ lo (pred p) = j
theorem tagD (m : N M) (a : RV A x) (b : Num A i) :
    D A (fun t => Tagged m (x t) (i t)) := by
  unfold Tagged Peak; wc <;> exact a.up.up
theorem tag_move (e : Agree s t m) (j : N M) : Tagged m s j → Tagged m t j := by
  rintro ⟨p,⟨⟨i,u,r,z⟩,q⟩,v⟩
  exact ⟨p,⟨⟨i,u,(e i u).symm.trans r,z⟩,fun i h l => q i h ((e i h).trans l)⟩,v⟩
theorem Peak.le (d : Peak m s p) (e : Peak m s q) : p ≤ q := by
  obtain ⟨i,l,u,rfl⟩ := d.1
  exact e.2 i l u
theorem tag_unique (d : Tagged m s p) (e : Tagged m s q) : p = q := by
  obtain ⟨a,u,rfl⟩ := d; obtain ⟨b,v,rfl⟩ := e
  rw [anti (u.le v) (v.le u)]

theorem hi_bound (i : N M) : hi i ≤ i := by
  have h := cpR (lo i) (hi i); rwa [coords] at h
theorem peak_exists (d : ¬Empty m s) : ∃ p, Peak m s p := by
  obtain ⟨i,h⟩ := not_forall.mp d
  obtain ⟨t,v⟩ := not_imp.mp h
  let P := fun j => ∃ i, i < m ∧ bit s i = 1 ∧ j ≤ hi i
  have t0 : P 0 := ⟨i,t,(IU863.Readout.bit_cases s i).resolve_left v,zle _⟩
  have a : LocalPred M P := by intro Γ A x r; unfold P; wc
  have b : Bounded P := by
    refine ⟨m,?_⟩
    rintro j ⟨i,l,_,r⟩
    exact llt (ll r (hi_bound _)) l
  obtain ⟨p,⟨r,u,z,w⟩,g⟩ := max_index a t0 b
  have bound (i) (l : i < m) (v : bit s i = 1) : hi i ≤ p :=
    (split_lt p _).resolve_left (fun f => g ⟨i,l,v,Sle.mpr f⟩)
  exact ⟨p,⟨r,u,z,anti (bound r u z) w⟩,bound⟩

theorem col_le (j : N M) (d : q ≤ p) : Masking.flip j q ≤ pushCol j p := by
  by_cases u : top j q = 0
  · rw [Masking.flip,ite_eq_left u]
    apply monoS
    rcases d with rfl|t
    · exact .inl rfl
    exact .inr (cp_lt (strictR j t))
  have h : q ≤ pushCol j p := ll d (.inr (ltS.mpr (cpR _ _)))
  rw [Masking.flip,ite_eq_right u]
  split
  · apply ll _ h
    have z : tailCol q < pushCol j (tailCol q) := ltS.mpr (cpR j (tailCol q)); rw [push_tail u] at z
    exact .inr z
  exact h

theorem leading (j : N M) (e : Peak m s p) (u : ¬Tagged m s j) :
    (∃ k, member m s (Masking.up j) k ∧ hi k = pushCol j p) ∧
    ∀ k, member m s (Masking.up j) k → hi k ≤ pushCol j p := by
  have t : lo (pred p) ≠ j := fun h => u ⟨p,e,h⟩
  have w : top j p = 0 := by unfold top; rw [ite_eq_right t]; simp
  constructor
  · obtain ⟨i,g,r,z⟩ := e.1
    exact ⟨_,⟨i,g,r,rfl⟩,by rw [Masking.up,hi_cp,z,Masking.flip,ite_eq_left w]⟩
  rintro _ ⟨i,g,r,rfl⟩
  rw [Masking.up,hi_cp]
  exact col_le j (e.2 i g r)

theorem distinct_good {j k : N M} (d : j ≠ k) (a : ¬Empty m s) (b : ¬Empty m t)
    (u : ¬Tagged m s j) (v : ¬Tagged m t k) :
    Different m s t (Masking.up j) (Masking.up k) := by
  obtain ⟨p,i⟩ := peak_exists a; obtain ⟨q,l⟩ := peak_exists b
  obtain ⟨⟨r,f,x⟩,c⟩ := leading _ i u; obtain ⟨⟨z,g,y⟩,h⟩ := leading _ l v
  by_cases w : member m t (Masking.up k) r
  · refine ⟨z,.inr ⟨g,fun t => d (cp_inj (injS (show pushCol j p = pushCol k q from anti ?_ ?_))).1⟩⟩
    · rw [← x]; exact h _ w
    rw [← y]; exact c _ t
  exact ⟨r,.inl ⟨f,w⟩⟩
end IU863.Labels.Walsh
end

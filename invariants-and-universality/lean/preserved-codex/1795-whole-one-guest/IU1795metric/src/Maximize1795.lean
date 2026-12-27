import WritePlan1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable (L : Rules c W N)
variable {F : Type} [AddCommGroup F] [DecidableEq F] {k : ℕ} {p : Fin k → ℕ × ℕ}
  {u₀ : Site W →₀ F} {l : Finset (Site W)}
open IU179.Packing

def Trimmed (x : Site W →₀ F) (r : Finset (Finset (Site W))) :=
  Admissible (allowed L) r ∧ ∀ t ∈ r, t.Nonempty ∧ t ⊆ x.support

def rate (i : Site W) := fee (L.deg i)

def score (x : Site W →₀ F) (r : Finset (Finset (Site W))) :=
  energy 4 r (squares (1 : AddGroupNorm F) (rate L) x)

theorem trim (x : Site W →₀ F) (r : Finset (Finset (Site W))) (hr : Admissible (allowed L) r) :
    ∃ t, Trimmed L x t ∧ score L x t = score L x r := by
  classical
  let cut (s : Finset (Site W)) := s ∩ x.support
  let s := r.filter fun a => (cut a).Nonempty
  have use {a} (h : a ∈ s) := (Finset.mem_filter.mp h).2
  have old {a} (h : a ∈ s) := (Finset.mem_filter.mp h).1
  have apart {a b} (h : a ∈ s) (g : b ∈ s) (ne : a ≠ b) :
      Disjoint (cut a) (cut b) :=
    Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hr.2 (old h) (old g) ne)
  have inj : Set.InjOn cut (s : Set _) := by
    intro a ha b hb e
    by_contra ne
    obtain ⟨i,hi⟩ := use ha
    exact Finset.disjoint_left.mp (apart ha hb ne) hi (e ▸ hi)
  refine ⟨s.image cut,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro t ht
    obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨n,hn,d,hd,q,v⟩ := hr.1 _ (old h)
    exact ⟨_,hn,_,hd,q,fun i hi => v i (Finset.mem_inter.mp hi).1⟩
  · intro t ht u hu ne
    obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b,g,rfl⟩ := Finset.mem_image.mp hu
    exact apart h g (fun e => ne (congrArg cut e))
  · intro t ht
    obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨use h,Finset.inter_subset_right⟩
  let sq := squares (1 : AddGroupNorm F) (rate L) x
  have eq (a) : ∑ i ∈ cut a, sq i = ∑ i ∈ a, sq i := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hi h
    have z : i ∉ x.support := fun hx => h (Finset.mem_inter.mpr ⟨hi,hx⟩)
    simp [sq,squares,IU179.Packing.coord,Finsupp.notMem_support_iff.mp z]
  unfold score energy
  rw [Finset.sum_image inj]
  refine (Finset.sum_congr (s₂ := s) rfl (g := fun a => (∑ i ∈ a, sq i) ^ ((4:ℝ)/2))
    (fun a _ => congrArg (fun t : ℝ => t ^ ((4:ℝ)/2)) (eq a))).trans ?_
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro a ha h
  have z := Finset.not_nonempty_iff_eq_empty.mp (fun u => h (Finset.mem_filter.mpr ⟨ha,u⟩))
  change (∑ i ∈ a, sq i) ^ ((4:ℝ)/2) = 0
  rw [← eq,z,Finset.sum_empty,Real.zero_rpow (by norm_num)]

def mass (x : Site W →₀ F) :=
  IU179.Packing.length (allowed L) (1 : AddGroupNorm F) (rate L) 4 x

theorem maxScore (x : Site W →₀ F) :
    ∃ t, Trimmed L x t ∧ score L x t = mass L x ^ (4 : ℕ) := by
  classical
  let s := x.support.powerset.powerset.filter (Trimmed L x)
  have eq (t) : t ∈ s ↔ Trimmed L x t := by
    unfold s
    rw [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨Finset.mem_powerset.mpr
      (fun i hi => Finset.mem_powerset.mpr (h.2 i hi).2),h⟩⟩
  have start : s.Nonempty := ⟨∅,(eq _).mpr (by simp [Trimmed,Admissible])⟩
  obtain ⟨t,h,b⟩ := Finset.exists_max_image s (score L x) start
  refine ⟨_,(eq _).mp h,?_⟩
  unfold mass
  rw [← Real.rpow_natCast,show ((4:ℕ):ℝ) = 4 by norm_num]
  apply le_antisymm
  · exact energy_le _ _ _ _ (by norm_num) _ ((eq _).mp h).1
  refine length_pow_le _ _ _ _ (by norm_num) _ ?_
  intro a ha
  obtain ⟨u,hu,l⟩ := trim L x a ha
  exact le_trans (le_of_eq l.symm) (b _ ((eq _).mpr hu))

end IU1795.Ordinary.Fourth
end

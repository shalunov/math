import CanonicalDomains1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Canonical
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

theorem tickEq {i j : ℕ} (e : (N.tick i).Equiv (N.tick j)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (PSet.mem_irrefl _ ((PSet.Mem.congr_left e).mp ((N.lt _ _).mpr h)))
  · exact h
  exact False.elim (PSet.mem_irrefl _ ((PSet.Mem.congr_left e).mpr ((N.lt _ _).mpr h)))

theorem ticks {n i : S.{u}} {k : ℕ} (down : ∀ n ∈ O, Normalize.sub n O)
    (e : n.Equiv (N.tick k)) : i ∈ n ↔ ∃ j : Fin k, i.Equiv (N.tick j.val) := by
  rw [PSet.Mem.congr_right e]
  constructor
  · intro h
    obtain ⟨j,u⟩ := N.enum _ (down _ (N.mem _) i h)
    exact ⟨⟨j,(N.lt _ _).mp ((PSet.Mem.congr_left u).mp h)⟩,u⟩
  exact fun ⟨j,u⟩ => (PSet.Mem.congr_left u).mpr ((N.lt _ _).mpr j.isLt)

theorem successor {n : S.{u}} {k : ℕ} (e : n.Equiv (N.tick k)) :
    next O n (N.tick (k+1)) := by
  refine ⟨(PSet.Mem.congr_left e).mpr (N.succ k).1,fun x hx h => ?_⟩
  exact ((N.succ k).2 x hx h).imp (PSet.Mem.congr_right e).mpr (fun u => u.trans e.symm)

/-- Compile a finite disjunction also for arities zero and one. -/
theorem existsFinD {k : ℕ} (a : T c R x) {p : Fin k → A → Prop}
    (d : ∀ i, D c R (p i)) : D c R (fun w => ∃ i, p i w) := by
  induction k with
  | zero => exact (a.eq a).neg.iff fun _ => by simp [PSet.Equiv.refl]
  | succ k ih =>
    exact ((d 0).or (ih (p := fun i => p i.succ) (fun i => d i.succ))).iff
      fun _ => by rw [Fin.exists_fin_succ]

/-- Finite tables with prescribed entries are realized by separation in V. -/
theorem clockGraph (c : Frame V m) (ho : O ∈ V) (down : ∀ n ∈ O, Normalize.sub n O)
    (hy : Y ∈ V) {n : S.{u}} {k : ℕ} (e : n.Equiv (N.tick k)) (f : Fin k → S.{u})
    (hf : ∀ i, f i ∈ Y) :
    ∃ g ∈ V, SetFunction n Y g ∧ ∀ i, pairSet (N.tick i.val) (f i) ∈ g := by
  let r (a b : S.{u}) := ∃ i : Fin k, a.Equiv (N.tick i.val) ∧ b.Equiv (f i)
  have d : Relation c r := by
    intro A R x y a b
    exact existsFinD a (p := fun i w => (x w).Equiv (N.tick i.val) ∧ (y w).Equiv (f i))
      fun i => (a.eq (con c (c.down ho (N.mem _)))).and (b.eq (con c (c.down hy (hf _))))
  have g : MapsTo n Y r := by
    intro i hi
    obtain ⟨j,u⟩ := (ticks down e).mp hi
    refine ⟨⟨_,hf j,j,u,.refl _⟩,?_⟩
    rintro _ _ _ _ ⟨a,x,v⟩ ⟨b,y,w⟩
    have h : a = b := Fin.ext (tickEq (x.symm.trans y))
    subst b
    exact v.trans w.symm
  obtain ⟨z,hz,p,q⟩ := d.graph (c.down ho ((PSet.Mem.congr_left e).mpr (N.mem _))) hy g
  exact ⟨z,hz,p,fun i => (q _ ((ticks down e).mpr ⟨i,.refl _⟩) _ (hf i)).mpr
    ⟨i,.refl _,.refl _⟩⟩

end IU1795.Ordinary.Canonical
end

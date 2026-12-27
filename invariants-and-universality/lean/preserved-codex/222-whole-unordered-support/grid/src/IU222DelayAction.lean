import IU222Delay
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y Z F : Real M → Real M}

theorem tap_before (e : tap q p i) :
    plus (delay q) (IU823FO.cut i (delay q)) = i ∧ IU823FO.cut i (delay q) < i ∧
      tint (IU823FO.cut i (delay q)) ≠ p := by
  obtain ⟨j,rfl⟩ := IU821FO.apart e.1
  rw [cut_plus,← e.2,delay,sp]
  exact ⟨rfl,ltS.mpr (leQ _ _),by rw [← sp]; exact Ne.symm (different q j)⟩

theorem gate_invol (q p : N M) (r : Real M) : gate q p (gate q p r) = r := by
  apply Real.by_bit
  intro i
  rw [gate_bit,lagBit,gate_bit,lagBit]
  by_cases e : tap q p i
  · have l : ¬tap q p (IU823FO.cut i (delay q)) := fun t => (tap_before e).2.2 t.2
    rw [ite_eq_left e,ite_eq_left e,gate_bit,lagBit,ite_eq_right l]
    rcases bit_cases r i with u|u <;> rcases bit_cases r (IU823FO.cut i (delay q)) with v|v <;>
      simp [u,v,bx,IU823FO.bool,nz]
  simp only [ite_eq_right e]

theorem gate_agree (q p : N M) (e : Agree r s i) : Agree (gate q p r) (gate q p s) i := by
  intro j l
  rw [gate_bit,gate_bit,lagBit,lagBit,e j l]
  by_cases u : tap q p j
  · rw [e _ (trans (tap_before u).2.1 l)]
  simp only [ite_eq_right u]

theorem gate_symmetry (x : Real M) (q p : N M) : Symmetry x (gate q p) := by
  refine ⟨fun r => gateD (Num.const _) (Num.const _) r,fun i r s => ⟨?_,gate_agree q p⟩,
    gate_invol q p,fun r => ?_⟩
  · intro e
    have u := gate_agree q p e
    rwa [gate_invol,gate_invol] at u
  have v := gate_le q p (gate q p r)
  rw [gate_invol] at v
  exact (degree_eq _ _).mpr ⟨join_le (join_l _ _) (v.trans (join_r _ _)),
    join_le (join_l _ _) ((gate_le q p r).trans (join_r _ _))⟩

theorem gate_lag (p b : N M) (e : d ≤ delay q) : Lag (gate q p) b d := by
  intro j r s u i l
  unfold diffAt
  rw [gate_bit,gate_bit,lagBit,lagBit]
  by_cases t : tap q p (site b d j i)
  · have z := (tap_before t).1
    have h : IU823FO.cut (site b d j i) (delay q) < baseAt b d j := by
      apply (split_lt _ _).resolve_right
      intro a
      have w := ll (monoR (delay q) a) (.inl z)
      rw [IU823FO.comm,site] at w
      exact nlt w (strictR _ (tll l e))
    rw [ite_eq_left t,ite_eq_left t,u _ h,xor_drop]
  simp only [ite_eq_right t]

theorem gate_control (ad : AD M) (o : Obstruction x n G C E) (h : Chart k f) (l : n ≤ pow k)
    (t : Indices M T) (b p : N M) (w : Chart d g) (v : 0 < d) (e : d ≤ delay q) :
    AE M (Control k f G E n T b d (gate q p)) :=
  control ad (gate_symmetry x q p) o h l t (gate_lag p b e) w v

end Switch
end IU222FO.Decode

import IU222DualCharacter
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
    {Y F : Real M → Real M}


open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 12000000
variable {m c h : N M} {A₀ B₀ : Real M → Z M}

def Lead (s : Real M) (i : N M) :=
  bit s i = 1 ∧ ∀ j, j < i → bit s j = 0

theorem leadD {s : Γ → Real M} {i : Γ → N M} (u : RV A s) (v : Num A i) :
    D A (fun z => Lead (s z) (i z)) := by
  let j := Num.norm (V.last A)
  exact ((bitD u v).eq (Num.const _)).and
    (D.allN ((j.lt v.up).imp ((bitD u.up j).eq (Num.const _))))

theorem leading (e : ¬IU863.Labels.Walsh.Empty m s) : ∃ i, i < m ∧ Lead s i := by
  have w : ∃ i, i < m ∧ bit s i = 1 := by
    apply byContradiction
    intro h
    exact e fun i l => (bit_cases s i).resolve_right (fun a => h ⟨i,l,a⟩)
  obtain ⟨⟨p,q⟩,z⟩ := min_spec (P:=fun i => i < m ∧ bit s i = 1)
    (fun i => (i.lt (Num.const _)).and ((bitD (RV.const _) i).eq (Num.const _))) w
  exact ⟨_,p,q,fun j g => (bit_cases _ _).resolve_right (fun a => z j g ⟨IU823FO.trans g p,a⟩)⟩

theorem Lead.le (e : Lead s i) (u : bit s j = 1) : i ≤ j :=
  (IU823FO.total _ _).resolve_right fun g => nz (u.symm.trans (e.2 j g))

theorem Lead.unique (e : Lead s i) (u : Lead s j) : i = j :=
  anti (e.le u.1) (u.le e.1)

theorem dark (q p m i : N M) (s : Real M) (a : bit s i = 0)
    (b : bit s (plus (delay q) i) = 0) : bit (dual q p m s) i = 0 := by
  rw [dual_bit,dualBit,a,b]; split <;> simp [bx,IU823FO.bool]

theorem lead_lower (e : Lead s i) (l : i < m) (g : tap q p i) :
    Lead (dual q p m s) (IU823FO.cut i (delay q)) := by
  obtain ⟨a,u,_⟩ := tap_before g
  constructor
  · rw [dual_bit,dualBit,a,e.1,e.2 _ u,ite_eq_left ⟨l,g.2⟩]
    simp [bx,IU823FO.bool,nz]
  intro j t
  apply dark _ _ _ _ _ (e.2 _ (IU823FO.trans t u))
  exact e.2 _ (tll (strictR _ t) (.inl a))

theorem lead_restore (e : Lead (dual q p m s) i) (l : i < m) (g : tap q p i) :
    Lead s (IU823FO.cut i (delay q)) := by
  have a := lead_lower e l g
  rwa [dual_invol] at a

end Switch
end IU222FO.Decode

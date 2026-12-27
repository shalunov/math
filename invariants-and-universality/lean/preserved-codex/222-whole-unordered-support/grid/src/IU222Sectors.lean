import IU222Leading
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

def baseDelay (d : N M) := delay (plus d (eight M))

def Sector (d p m : N M) (s : Real M) :=
  ∃ i, i < m ∧ Lead s i ∧ baseDelay d ≤ i ∧ tint i = p

theorem sectorD (d p m : N M) : Region M (Sector d p m) := by
  intro Γ A s u
  let i := Num.norm (V.last A)
  exact D.exN ((i.lt (Num.const _)).and ((leadD u.up i).and
    (((Num.const _).le i).and ((tintD i).eq (Num.const _)))))

theorem sector_local (d p : N M) : Local m (Sector d p m) := by
  rintro r s a ⟨i,l,⟨u,v⟩,w,j⟩
  exact ⟨i,l,⟨(a _ l).symm.trans u,fun k z => (a _ (IU823FO.trans z l)).symm.trans (v k z)⟩,w,j⟩

theorem route_lt (d : N M) (e : i < j) : delay (plus d i) < delay (plus d j) :=
  ss.mpr (llt (.inr (next _)) (evlt (strictR _ e)))

theorem channel_lead (l : Lead (dual q p m s) i) (_b : tint i = p)
    (u : Lead (dual h p m s) j) (e : tint j = p) : i ≤ j := by
  have v := u.1
  rw [dual_keeps e,← dual_keeps e q m] at v
  exact l.le v

theorem exclusive (x : i < eight M) (y : j < eight M)
    (u : Sector d p m (dual (plus d i) p m s))
    (v : Sector d p m (dual (plus d j) p m s)) : i = j := by
  obtain ⟨a,l,c,t,e⟩ := u
  obtain ⟨b,h,f,w,g⟩ := v
  have q := anti (channel_lead c e f g) (channel_lead f g c e)
  subst b
  have A : tap (plus d i) p a := ⟨ll (.inr (route_lt d x)) t,e⟩
  have B : tap (plus d j) p a := ⟨ll (.inr (route_lt d y)) w,g⟩
  have r := (lead_restore c l A).unique (lead_restore f h B)
  have a₁ := (tap_before A).1
  rw [r] at a₁
  have eq := a₁.trans (tap_before B).1.symm
  rw [IU823FO.comm,IU823FO.comm (delay (plus d j))] at eq
  rcases IU823FO.total i j with h|h
  · rcases h with h|h
    · exact h
    exact (nlt (.inl eq.symm) (strictR _ (route_lt d h))).elim
  exact (nlt (.inl eq) (strictR _ (route_lt d h))).elim

end Switch
end IU222FO.Decode

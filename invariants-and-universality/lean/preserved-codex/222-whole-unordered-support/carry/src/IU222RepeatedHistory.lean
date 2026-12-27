import IU222HistoryStops
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P L R Q : Real M → Prop} {X Y : Real M → Real M} {U : N M → Real M → Prop}
  {a b : N M}

/-- A bound on observation tests at stopping histories extends to the
whole repeatedly hit event, even when the latter also uses future input.
The approximation to Q uses the recovered pair, on the actual law. -/
theorem history_weigh (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (s : IsObserved P X Y) (l : Region M L) (v : Region M R) (u : ChoiceDef M U)
    (m : Adapted P X Y U) (q : Region M Q) (z : ∀ r, Q r → P r ∧ Often U r)
    (f : ∀ w B, Region M B → MeasuredBy (History P X w) Y B →
      (∀ r, B r → U (lo w) r) → Weigh B L R a b) :
    Weigh Q L R a b := by
  let J := fun r => if Q r then (1 : N M) else 0
  have j : IndexD M J := fun r => Num.cond (q r) (Num.const _) (Num.const _)
  apply weigh_approx l v q
  intro k
  obtain ⟨t,d⟩ := prefix_table (Y:=fun r => join (Y r) (X r)) ad p
    (fun r => (y r).join (x r)) j (fun r u h g e =>
      congrArg _ (s r u h g (join_inj e).2 (join_inj e).1)) k
  let H := FirstHit P X Y U t
  have hd : ChoiceDef M H := firstD p x y u t
  have g : Region M (fun r => ∃ w, H w r) := by
    intro Γ A r w
    exact D.exN (hd (Num.norm (V.last _)) w.up)
  have h (w) : Weigh (H w) L R a b :=
    f w _ (fun r => hd (Num.const _) r) (first_measured m t w) (fun _ c => c.2.2.2.2.1)
  refine ⟨_,g,weigh_union ad l v hd h (fun _ _ _ => first_unique),d.sub ?_⟩
  intro r bad
  by_cases e : Q r
  · refine ⟨(z r e).1,fun a => bad ⟨fun _ => e,fun _ => ?_⟩⟩
    apply first_exists u (z r e).1 _ (z r e).2
    rw [a]; exact ite_eq_left e
  obtain ⟨w,c⟩ : ∃ w, H w r := not_not.mp (fun a => bad (iff_of_false a e))
  refine ⟨c.1.1,fun a => ?_⟩
  have eq : J r = 0 := ite_eq_right e
  exact nz (c.2.2.1.symm.trans (a.trans eq))

theorem self_mass_null (p : Region M P) (u : MassLE P P b a) (z : a < b) :
    Vanishes P := by
  apply byContradiction
  intro e
  obtain ⟨m,t⟩ := units_grow p e 0 a
  have h := ll (wt_monoL _ (Sle.mpr z)) (massLE_def.mp u (plus 0 m))
  rw [wt_s,weighted_s] at h
  exact nlt h (strictR _ t)

end IU222FO.Decode

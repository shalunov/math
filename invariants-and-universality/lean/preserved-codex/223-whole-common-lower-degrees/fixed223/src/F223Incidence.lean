import F223Cloud
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}
variable {P R : Real M → Prop}

/-- Pairs of a word in the parent set and a generator seeing the
child set. All evaluations are within one internally finite cube. -/
def Incident (n m : N M) (R P : Real M → Prop) (u : N M) :=
  slice R n (lo u) ∧ hi u < m ∧ P (motion (hi u) (unword (lo u)))

theorem incidentD (n m : N M) (r : Region M R) (p : Region M P) :
    LocalPred M (Incident n m R P) := by
  intro Γ A i z
  exact (slice_local r n z.lo).and
    ((z.hi.lt (Num.const _)).and (p (signals M z.hi (unwordD z.lo))))

theorem incident_card (n m : N M) (r : Region M R) (p : Region M P) :
    IU821FO.Card (Incident n m R P) (count (Incident n m R P)) := by
  obtain ⟨k,h⟩ := (size_card r n).bounded
  apply counted (incidentD n m r p)
  refine ⟨cp k m,fun i g => ?_⟩
  have v := cp_lt (tll (strictR (lo i) g.2.1) (monoL m (.inr (h _ g.1))))
  rwa [unpair] at v

theorem incident_lower (ad : AD M) (r : Region M R) (p : Region M P)
    (t : Local n R) (v : ∀ x, R x → Crowded (pow l) motion P x) :
    stretch (size R n) l ≤ count (Incident n (ev (pow l)) R P) := by
  let m := ev (pow l)
  let E := fun w a => a < m ∧ P (motion a (unword w))
  have d : SeqDef M E := fun i j => (j.lt (Num.const _)).and (p (signals M j (unwordD i)))
  have a (w) (h : slice R n w) : Embeds (Level l) (E w) := by
    have c := tally_card (P:=fun i => P (motion i (unword w))) m
      (fun i => p (signals M i (RV.const _)))
    exact (embeds_iff (level_count _) c).mpr (v _ (at_word h t))
  obtain ⟨g,h⟩ := uniform ad (slice_local r n) (P:=fun _ => Level l)
    (fun _ z => levelD (Num.const _) z) d a
  let f := fun z => cp (lo z) (IU821FO.row M g (lo z) (hi z))
  have u : Inside f := by
    let z := Num.norm (V.root M)
    exact graph_exists (z.lo.cp ((rowD (V.const g) z.lo).call z.hi))
  apply (copy_count (slice_local r n) (size_card r n) l).le (incident_card n m r p) u
  · rintro _ ⟨w,z,rfl,b,c⟩
    simp only [Incident,f,lo_cp,hi_cp]
    exact ⟨b,(h _ b).1 z c⟩
  rintro _ _ ⟨w,z,rfl,b,c⟩ ⟨s,t,rfl,_,e⟩ j
  simp only [f,lo_cp,hi_cp] at j
  obtain ⟨rfl,k⟩ := cp_inj j
  rw [(h _ b).2 _ _ c e k]

/-- All the interrogated bit addresses can be put in the same finite
prefix simultaneously, even when the arity is nonstandard. -/
theorem local_motion (n m : N M) (p : Local n P) :
    ∃ k, ∀ a, a < m → Local (plus n k) (fun r => P (motion a r)) := by
  have z : Inside (fun i : N M => jump (lo i) (hi i)) := by
    let i := Num.norm (V.root M)
    exact graph_exists ((((FnV.fixed (rows_computable (fun _ : N M => 0)).1.1).call i.hi.lo).cp
      (walkD i.lo i.hi.hi)))
  obtain ⟨k,b⟩ := finite_bound z (cp m n)
  refine ⟨S k,fun a h r s e => p _ _ ?_⟩
  intro i t
  have l := b (cp a i) (cp_lt (tll (strictR a t) (monoL n (.inr h))))
  rw [lo_cp,hi_cp] at l
  rw [motion,motion,reindex_bit (jump_computable (bit r) _).1.1,
    reindex_bit (jump_computable (bit r) _).1.1]
  exact e _ (tll (ltS.mpr l) (leQ _ _))

end IU223FO.Fixed

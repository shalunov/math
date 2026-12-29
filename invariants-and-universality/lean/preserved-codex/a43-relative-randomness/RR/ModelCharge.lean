import RR.ModelClipped
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

variable {U : Real M → Prop} {b t d : N M}

theorem cheaper (h : Thin U t) (l : b ≤ t) : Thin U b := by
  obtain ⟨E,v,e⟩ := h
  obtain ⟨n,rfl⟩ := apart l
  apply Thin.sub (P:=OpenAt E (plus b n)) _ e
  apply Consumer.thin_level
  intro j
  have z := (bound_iff _ _).mp v j
  rw [stretch_assoc] at z
  exact ll (Reading.stretch_ge _ _) z

theorem row_sum (p : ChoiceDef M P) (l : ∀ i, i < pow d → Local n (P i))
    (h : ∀ i, i < pow d → Thin (P i) (plus b d)) :
    Thin (fun x => ∃ i, i < pow d ∧ P i x) b := by
  let F := fun i => slice (P i) n
  have u : SeqDef M F := by
    intro Γ A I J i j
    apply D.exR
    let x := RV.view (V.last A)
    exact (j.up.eq (cylD x (Num.const _))).and (p i.up x)
  have a : Region M (fun x => ∃ i, i < pow d ∧ P i x) := by
    intro Γ A X x
    apply D.exN
    let i := Num.norm (V.last A)
    exact (i.lt (Num.const _)).and (p i x.up)
  have v : Local n (fun x => ∃ i, i < pow d ∧ P i x) := by
    rintro x y e ⟨i,t,g⟩
    exact ⟨i,t,l i t x y e g⟩
  apply Reading.clopen_thin a v
  have e : slice (fun x => ∃ i, i < pow d ∧ P i x) n = Rows F (pow d) := by
    funext w
    apply propext
    exact ⟨fun ⟨x,q,i,g,y⟩ => ⟨i,g,x,q,y⟩,fun ⟨i,g,x,q,y⟩ => ⟨x,q,i,g,y⟩⟩
  rw [size,e]
  exact scaled_sum u (n:=n) (fun _ _ ⟨x,g,_⟩ => ⟨x,g⟩)
    (fun i t => clopen_price (U:=P i) (fun x => p (Num.const _) x) (l i t) (h i t))

theorem moved_sum (r : Rays M) (u : Region M U) (l : Local n U)
    (h : Thin U (plus b d)) :
    Thin (fun x => ∃ i, i < pow d ∧ U (r.act i x)) b := by
  obtain ⟨k,t⟩ := r.reaches_all (pow d) n
  apply row_sum (P:=fun i x => U (r.act i x)) (n:=k) (fun i x => u (r.actD i x))
  · exact fun i a => r.pre_local (t i a) l
  exact fun i _ => r.preserve_thin i u l h

theorem eight_pow (d : N M) : eight (pow d) = pow (S (S (S d))) := by
  simp only [eight,pow,ev,stretch_s]

/-- Finite, integer-valued inequality on the clopen cube. -/
def CrowdCap (r : Rays M) (m b a : N M) :=
  ∀ t, stretch (size (panel t) (lo t)) b ≤ pow (lo t) →
    ∀ n, Local n (crowd r m (panel t)) →
      stretch (size (crowd r m (panel t)) n) a ≤ pow n

theorem crowd_price {r : Rays M} (h : CrowdCap r m b n) (q : Thin (panel t) b) :
    Thin (crowd r m (panel t)) n := by
  obtain ⟨v,e⟩ := crowd_local r m (panelR t) (panelL t)
  exact Reading.clopen_thin (crowdR r m (panelR t)) e
    (h t (clopen_price (panelR _) (panelL _) q) v e)

theorem budget_step (h : CrowdCap (west M) (pow d) b (S (S b)))
    (v : CrowdCap (north M) k b (plus (S (S (S b))) (S (S (S d))))) :
    BudgetStep (pow d) k b := by
  intro t q
  have z := crowd_price v q
  obtain ⟨n,l⟩ := crowd_local (north M) k (panelR t) (panelL t)
  have a := moved_sum (west M) (crowdR _ _ (panelR _)) l z
  have c := (crowd_price h q).either ((cheaper z (leP _ _)).either a)
  unfold spill
  rw [eight_pow d]
  exact c

theorem large_residue {E : Real M}
    (h : CrowdCap (west M) (pow d) b (S (S b)))
    (v : CrowdCap (north M) k b (plus (S (S (S b))) (S (S (S d)))))
    (q : Bound E (S b)) (p : 0 < k) :
    Clean (moves (pow_pos d) p) (residue (pow d) k E (S b)) ∧
    (∀ x, residue (pow d) k E (S b) x → ¬OpenAt E (S b) x) ∧
    Thin (fun x => ¬residue (pow d) k E (S b) x) b :=
  ⟨residue_clean _ _ _ _ _ _,residue_safe _ _ _ _,residue_price (budget_step h v) q⟩

end Shift
end Lottery
end Listing
end RR.Internal

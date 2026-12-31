import CohenInternal.CommonHorizon
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading Listing.Lottery Listing.Lottery.Shift

variable {F₀ : N M → N M → Prop} {r t h l b₀ : N M}

variable {D₀ D₁ : N M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}

def three (M : Model.{u}) : N M := S (S 1)
theorem three_sum (n : N M) : plus n (three M) = S (S (S n)) := by
  rw [three,show (1:N M) = S 0 from rfl,ps,ps,ps,p0]

theorem fail_majorityD (p : Op M) (B : Real M) (f : Inside a) (w : N M) :
    LocalPred M (fun i => ¬Majority w (fun r => Hits p (graph (join B r)) (a i))) := by
  intro Γ C I i
  have h := (projectL p ident (kon w)).definition ((FnV.fixed f).call i) (RV.const (graph B))
  simp only [acceptedL_iff] at h
  exact h.neg

/-- Quantitative backward projection at a fair coordinate. This loose
factor eight is uniform in the number of tickets, the cylinder and the
operator. It is used with a correspondingly smaller initial error. -/
theorem fair_tickets (f : Inside a) (p : Op M) (B : Real M) (m b : N M)
    (y : Relative99 P₁ w) (s : Thin Q₁ (S (S (S (lo w)))))
    (g : ∀ r, P₁ r → ¬Q₁ r → Rare m (plus (three M) b)
      (fun i => ¬Hits p (graph (join B r)) (a i))) :
    Rare m b (fun i => ¬Majority w (fun r => Hits p (graph (join B r)) (a i))) := by
  obtain ⟨U,k,h,b₁⟩ := y
  obtain ⟨X,u,q⟩ := s
  let j := S (S (S (lo w)))
  obtain ⟨n,l,t⟩ := common_depth f p B U X m (plus (three M) b) w j
    (fun r c z e => g r (h r ((sample_mem _).same c) z) (fun a => e (q r a)))
  let F (i : N M) (r : Real M) :=
    InCyl r w ∧ ¬Fault U X j n r ∧ ¬Detected p B r (a i) n
  have d : ChoiceDef M F := by
    intro Γ C I Y i x
    exact (inCylD x (Num.const _)).and ((faultR _ _ _ _ x).neg.and
      (detectedD _ (RV.const _) x ((FnV.fixed f).call i) (Num.const _)).neg)
  have v (i) : Local n (F i) := by
    rintro x y a ⟨c,g,h⟩
    exact ⟨c.transfer (a.mono l),(faultL _ _ _ _).neg _ _ a g,
      by unfold Detected; rwa [← cyl_eq a]⟩
  apply clopen_markov (w:=w) (t:=three M) (fail_majorityD p B f w) d v (fun _ _ y => y.1) l
  · intro i _ z r
    rw [three_sum] at r
    have v : Relative99 (fun r => InCyl r w ∧ ¬OpenAt U 0 r) w :=
      ⟨U,k,fun _ a b => ⟨(sample_mem _).transfer a,b⟩,b₁⟩
    have e : Thin (fun r => OpenAt X j r) j := ⟨X,u,fun _ t => t⟩
    apply z
    apply v.off (e.either r)
    rintro r ⟨a,h⟩ o
    apply Detected.sound (k:=n)
    apply byContradiction
    intro m
    exact o (.inr ⟨a,fun t => t.elim (fun x => h (stage_open _ x))
      (fun x => o (.inl (stage_open _ x))),m⟩)
  intro r
  have v : LocalPred M (fun i => F i r) := fun i => d i (RV.const r)
  by_cases z : InCyl r w ∧ ¬Fault U X j n r
  · exact (t _ z.1 z.2).sub (unresolvedD p B r f n) v (fun _ _ y => y.2.2)
  have e : tally (fun i => F i r) m = 0 :=
    (tally_card v m).eq (Card.zero fun _ y => z ⟨y.1.1,y.1.2.1⟩)
  rw [e,zero_stretch]
  exact zle _

end CohenWords.Internal

import CohenAssembly.Failure
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenAssembly
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}

variable {T₀ : Real M → Prop} {F : N M → Real M → Prop}

/-- A common index works on all but one sixteenth of the cylinder
in addition to the original exceptional part. -/
theorem common_index (ad : AD M) (d : ChoiceDef M F) (u : nested F)
    (r : Region M T₀) (h : ∀ x, T₀ x → ∃ i, F i x)
    (a : Thin (fun x => InCyl x w ∧ ¬T₀ x) (margin w)) :
    ∃ i, Thin (fun x => InCyl x w ∧ ¬F i x) (eighth w) := by
  obtain ⟨i,b⟩ := eventually_on ad d u r h (margin w)
  refine ⟨i,(a.either b).sub ?_⟩
  rintro x ⟨v,g⟩
  exact (Classical.em (T₀ x)).elim (fun p => .inr ⟨p,g⟩) (fun p => .inl ⟨v,p⟩)

theorem candidate_exists (ad : AD M) (q : typical e d a₀ B k G)
    (a : Thin (fun x => InCyl x k ∧ ¬fails e d a₀ b₀ B G x) (margin k))
    (n j : N M) (p : InCyl G j) : ∃ w, candidate e d a₀ B k (cp n j) w := by
  let l := plus n (S j)
  obtain ⟨i,h⟩ := common_index ad (spreadsD e d a₀ B G l) (spreads_mono _ _ _ _ _ _)
    (failsR _ _ _ _ _ _) (fun _ f => fails.spread f l) a
  let t := plus i (lo j)
  let w := Cyl G t
  have g := chart_stages e d a₀ B G l w t
  have b : large e d a₀ B G l w t k := by
    apply high_of_full ad g
    apply h.sub
    rintro x ⟨u,v⟩
    exact ⟨u,fun z => v ((chart_iff _ _ _ _ _ _ _ _ _).mpr
      (spreads_mono _ _ _ _ _ _ (leP _ _) _ z))⟩
  obtain ⟨u,f,z⟩ := q.promote (own G t) b
  refine ⟨w,?_⟩
  simp only [candidate,rankCost,lo_cp,hi_cp]
  exact ⟨finer.cyl p (leQ _ _),u,t,f,z⟩

theorem limsup_contradiction (ad : AD M) (q : typical e d a₀ B k G)
    (a : Thin (fun x => InCyl x k ∧ ¬fails e d a₀ b₀ B G x) (margin k)) : False := by
  obtain ⟨n,h⟩ := common_index ad (safeD e d a₀ B G k) (safe_mono _ _ _ _ _ _)
    (failsR _ _ _ _ _ _) (fun _ f => fails.avoid f k) a
  obtain ⟨j,w,m,u,v,g⟩ := q.accept (q.cover (candidate_exists ad q a n))
  apply high_not_small ad (chart_stages e d a₀ B G (plus n (S j)) w m) g
  apply h.sub
  rintro x ⟨b,p⟩
  exact ⟨b,fun f => f n (refl _) j w u v m ((chart_iff _ _ _ _ _ _ _ _ _).mp p)⟩

theorem thin_failures (ad : AD M) (q : ∀ c, typical e d a₀ B c G) (b l : N M) :
    Thin (fails e d a₀ b B G) l := by
  apply Classical.byContradiction
  intro v
  obtain ⟨c,a⟩ := localize ad (failsR _ _ _ _ _ _) v
  exact limsup_contradiction ad (q c) a

end CohenAssembly

import FirstJump.Internal.Estimates.Null

/-! Internal Fatou for definable events. Only sections in the vertex
variable need be open, so discontinuous scalar transforms are allowed. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open Dyad RR.Internal RR.Internal.Listing

variable {P Q : Real M → Prop} {a b : Dyad M}

theorem ceiling_of_approx
    (e : ∀ k, ∃ U, Ceiling U a ∧ Thin (fun x => P x ∧ ¬U x) k) :
    Ceiling P a := by
  intro k
  obtain ⟨U,p,q⟩ := e (S k)
  obtain ⟨E,r,g⟩ := p (S k)
  obtain ⟨B,h,f⟩ := q
  have d : Region M (fun x => OpenAt E 0 x ∨ OpenAt B (S k) x) :=
    fun x => (openR _ _ x).or (openR _ _ x)
  obtain ⟨W,v⟩ := solo_open d ((openO _ _).either (openO _ _))
  refine ⟨W,fun x t => (v x).mpr (if u : U x then .inl (r x u) else .inr (f x ⟨t,u⟩)),?_⟩
  intro n
  obtain ⟨m,l,z⟩ := compact_union (stageR W 0 n) (stageL W 0 n)
    (fun x p => (v x).mp (stage_open x p))
  have t : vol (stage E 0 m) m ≤ a + unit (S k) := g m
  have u : vol (stage B (S k) m) m ≤ unit (S k) := (bound_iff _ _).mp h m
  exact le_le (vol_union (stageR _ _ _) (stageR _ _ _) (stageR _ _ _) (stageL _ _ _) l z)
    (le_le (mono t u) (le_le (assoc _ _ _) (mono (le_self _) (two_halves k))))

theorem Ceiling.mono (u : Ceiling P a) (v : a ≤ b) : Ceiling P b := by
  intro k
  obtain ⟨U,r,h⟩ := u k
  exact ⟨U,r,fun n => le_le (h n) (Dyad.mono v (le_self _))⟩

theorem Ceiling.ae (u : Ceiling P a) (v : NullSet (fun x => Q x ∧ ¬P x)) : Ceiling Q a :=
  ceiling_of_approx (fun k => ⟨P,u,v k⟩)

theorem eventual_price (ad : AD M) {V W : N M → Real M → Prop}
    (d : Region M P) (e : ChoiceDef M V)
    (lim : ∀ x, P x → ∃ i, ∀ j, i ≤ j → V j x)
    (ae : ∀ i, NullSet (fun x => V i x ∧ ¬W i x))
    (price : ∃ j, ∀ i, j ≤ i → Ceiling (W i) b) : Ceiling P b := by
  let J := fun i x => P x → ∀ j, i ≤ j → V j x
  have u : ChoiceDef M J := by
    intro Γ A I X i x
    apply D.imp (d x)
    apply D.allN
    let j := Num.norm (IU823FO.V.last A)
    exact (i.up.le j).imp (e j x.up)
  have v : nested J := fun z _ q p j y => q p j (ll z y)
  have w (x) : ∃ i, J i x := by
    by_cases g : P x
    · obtain ⟨i,b⟩ := lim x g
      exact ⟨i,fun _ => b⟩
    exact ⟨0,fun a => (g a).elim⟩
  obtain ⟨i,l⟩ := price
  refine ceiling_of_approx (fun k => ?_)
  obtain ⟨j,g⟩ := eventual_all ad u v w k
  refine ⟨V (plus i j),(l _ (leP _ _)).ae (ae _),?_⟩
  exact g.sub fun x p q => p.2 (q p.1 _ (leQ _ _))

theorem model_fatou (ad : AD M) {V W : N M → Real M → Prop}
    {F : N M → Dyad M} {r c : N M}
    (d : Region M P) (e : ChoiceDef M V)
    (lim : ∀ x, P x → ∃ i, ∀ j, i ≤ j → V j x)
    (ae : ∀ i, NullSet (fun x => V i x ∧ ¬W i x))
    (price : ∀ i, Ceiling (W i) (F i))
    (h : InternalSeq F) (s : Steps r c F) (t : Under r c F b) : Ceiling P b := by
  obtain ⟨i,l⟩ := t.later h s
  exact eventual_price ad d e lim ae ⟨i,fun j v => (price j).mono (le_of (l j v))⟩

end FirstJump.Internal.Estimates

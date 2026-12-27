import F223Limit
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

/-- Both input sets in this counting test are on a *single* finite cube. -/
def CubeGap (m Q : N M) (σ : N M → Real M → Real M) (k : N M) :=
  ∀ (n : N M) (P R : Real M → Prop), Region M P → Local n P →
    stretch (size P n) k ≤ pow n → Region M R → Local n R →
    (∀ r, R r → Split m Q σ P r) → stretch (size R n) (S k) ≤ pow n

def Caught (Z : Real M) (k : N M) (σ : N M → Real M → Real M)
    (n a : N M) (r : Real M) :=
  ∀ s, Agree r s n → stage Z k n (σ a s)
def Trapped (Z : Real M) (k m Q : N M) (σ : N M → Real M → Real M)
    (n : N M) (r : Real M) :=
  ∀ c, c < lo Q → ∃ a, a < m ∧ Seat Q c a ∧ Caught Z k σ n a r

theorem caughtD {i a : Γ → N M} {r : Γ → Real M} (Z : Real M) (k : N M)
    (d : Signals M σ) (u : Num A i) (v : Num A a) (t : RV A r) :
    D A (fun x => Caught Z k σ (i x) (a x) (r x)) := by
  let s := RV.view (V.last A)
  apply allR
  exact (agreeD t.up s u.up).imp (stageD (RV.const _) (Num.const _) u.up (d v.up s))

theorem trappedD (Z : Real M) (k m Q : N M) (d : Signals M σ) :
    ChoiceDef M (Trapped Z k m Q σ) := by
  intro Γ A i x j t
  apply D.allN
  let c := Num.norm (V.last A)
  let a := Num.norm (V.last A.up)
  apply (c.lt (Num.const _)).imp
  apply D.exN
  exact (a.lt (Num.const _)).and
    ((((Num.const Q).look c.up).look a).eq (Num.const 0) |>.and
      (caughtD Z k d j.up.up a t.up.up))

theorem trapped_local (Z : Real M) (k m Q : N M) (σ : N M → Real M → Real M)
    (n : N M) : Local n (Trapped Z k m Q σ n) := by
  intro x y h u c l
  obtain ⟨a,w,e,t⟩ := u c l
  exact ⟨a,w,e,fun z p => t z (fun i g => (h i g).trans (p i g))⟩

theorem caught_larger {k : N M} (e : n ≤ l) (g : Caught E₀ k σ n a₀ r₀) :
    Caught E₀ k σ l a₀ r₀ :=
  fun s u => stage_mono e _ (g s (u.mono e))

theorem caught_later (s : Shifts x m σ) (l : a₀ < m)
    (g : OpenAt E₀ b (σ a₀ r₀)) : ∃ n, Caught E₀ b σ n a₀ r₀ := by
  obtain ⟨i,v⟩ := (covered _ _ _).mp g
  obtain ⟨f,_,z,t,_,_,_,_,e⟩ := symmetries s _ l
  obtain ⟨k,h⟩ := finite_bound t.1 i
  refine ⟨plus i (S k),fun r u => stage_mono (leP _ _) _ ((stageL _ _ _) _ _ ?_ v)⟩
  rw [e,e]
  apply add_move _ (fun _ _ => rfl)
  intro j a
  rw [reindex_bit t.1,reindex_bit t.1]
  exact u _ (tll (ltS.mpr (h j a)) (leQ _ _))

theorem trap_later {P : Real M → Prop} (d : Signals M σ) (s : Shifts x m σ)
    (e : ∀ r, P r → OpenAt E₀ b r) (g : Split m Q σ P r₀) :
    ∃ n, Trapped E₀ b m Q σ n r₀ := by
  let T := fun c n => ∃ a, a < m ∧ Seat Q c a ∧ Caught E₀ b σ n a r₀
  have q : SeqDef M T := by
    intro Γ A i j t v
    apply D.exN
    let a := Num.norm (V.last A)
    exact (a.lt (Num.const _)).and
      ((((Num.const Q).look t.up).look a).eq (Num.const 0) |>.and
        (caughtD E₀ b d v.up a (RV.const _)))
  have p (c) (l : c < lo Q) : ∃ n, T c n := by
    apply byContradiction
    intro bad
    apply g
    refine ⟨c,l,fun a ha u y => ?_⟩
    obtain ⟨n,h⟩ := caught_later s ha (e _ y)
    exact bad ⟨n,a,ha,u,h⟩
  obtain ⟨L,h⟩ := finite_witnesses q p
  refine ⟨L,fun c l => ?_⟩
  obtain ⟨n,k,a,j,z,w⟩ := h c l
  exact ⟨a,j,z,caught_larger (.inr k) w⟩

/-- Lift the finite inequality to all covered events, with the exact
dyadic budget. There is no approximation loss at the limit. -/
theorem gap_of_cube (d : Signals M σ) (s : Shifts x m σ) (h : CubeGap m Q σ l) :
    Expands m Q σ l := by
  rintro P _ ⟨Z,c,e⟩
  have a : ∀ i j, i ≤ j → ∀ r, Trapped Z l m Q σ i r → Trapped Z l m Q σ j r := by
    intro i j b r p q v
    obtain ⟨a,z,t,u⟩ := p q v
    exact ⟨a,z,t,caught_larger b u⟩
  have good (n) : stretch (size (Trapped Z l m Q σ n) n) (S l) ≤ pow n := by
    apply h n (stage Z l n) _ (stageR _ _ _) (stageL _ _ _) ((bound_iff _ _).mp c n)
      (fun r => trappedD Z l m Q d (Num.const _) r) (trapped_local _ _ _ _ _ _)
    rintro r t ⟨q,v,u⟩
    obtain ⟨a,z,p,w⟩ := t q v
    exact u a z p (w r (fun _ _ => rfl))
  exact (increasing_thin (trappedD Z l m Q d) (trapped_local _ _ _ _ _) a _ good).sub
    (fun _ g => trap_later d s e g)

end IU223FO.Fixed

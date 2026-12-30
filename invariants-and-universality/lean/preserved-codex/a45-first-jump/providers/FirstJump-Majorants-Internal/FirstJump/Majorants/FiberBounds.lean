import FirstJump.Majorants.Open
import FirstJump.Majorants.Limit
/-! The lower cut for the open seed probability, with its actual topology
and the product bound on the u and seed tapes for each fixed m. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Rounding Cubical Listing.Lottery Listing.Lottery.Shift
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {X Y B : Γ → Real M}
variable {m n h d a q r : N M} {E b U Z α β : Real M} {g lev : Fn M}

/-- B_h(b,p;x) > a / 2^q, witnessed by an internal finite stage. -/
def Above (E b Z : Real M) (h : N M) (x : Real M) (a q : N M) :=
  ∃ n, stretch a n < stretch (size (Fiber E b Z h n x) n) q

theorem aboveD (E : Real M) (u : RV A B) (v : RV A X) (w : Num A i)
    (x : RV A Y) (s : Num A j) (t : Num A k) :
    D A (fun z => Above E (B z) (X z) (i z) (Y z) (j z) (k z)) := by
  let n := Num.norm (V.last A)
  apply D.exN
  apply (stretchD s.up n).lt
  apply stretchD _ t.up
  apply countD (A:=A.up) (P:=fun z => slice (Fiber E (B z.1) (X z.1) (i z.1) (asN M z.2) (Y z.1))
    (asN M z.2))
  apply D.exR
  let y := RV.view (V.last A.up.up)
  exact ((Num.norm (V.last A.up)).up.eq (cylD y n.up.up)).and
    (trialD E u.up.up.up v.up.up.up w.up.up.up n.up.up (x.up.up.up.join y))

theorem above_open (t : Above E b Z h α a q) :
    ∃ l, ∀ {b' U β : Real M}, Agree b b' l → Reads Z U l → Agree α β l →
      Above E b' U h β a q := by
  obtain ⟨n,p⟩ := t
  obtain ⟨l,v⟩ := persistent (E:=E) (h:=h) (b:=b) n
  refine ⟨plus l n,fun {b' U β} b₁ e z => ⟨n,tll p (stretch_mono _ ?_)⟩⟩
  apply size_mono (fiberR _ _ _ _ _ _) (fiberR _ _ _ _ _ _)
  rintro s ⟨w,d,c,y⟩
  refine ⟨w,d,v (b₁.mono (leP _ _)) (smaller e (leP _ _)) w d.1 c,?_⟩
  rw [pair_join,seed_join] at y ⊢
  exact ⟨y.1.transfer (z.mono (ll (leP _ _) (ll d.2.1 (leQ _ _)))),y.2⟩

theorem above_thin (E b Z : Real M) (h : N M) (x : Real M) (q : N M) :
    ¬ Above E b Z h x 1 q ↔ Thin (Event E b Z h x) q := by
  let P := fun n => Fiber E b Z h n x
  have d : ChoiceDef M P := fun n s => trialD E (RV.const _) (RV.const _) (Num.const _) n
    ((RV.const _).join s)
  have r : nested P := fun l _ => trial_mono l (fun _ _ t => t) _
  constructor
  · intro p
    have e (n) : Thin (P n) q := Reading.clopen_thin (fiberR _ _ _ _ _ _) (fiberL _ _ _ _ _ _)
      ((total _ _).resolve_right (fun t => p ⟨n,t⟩))
    exact (union_price d r (fun n => (fiberL _ _ _ _ n _).overt) e).sub
      (fun s => (event_iff _ _ _ _ _ _).mp)
  rintro u ⟨n,p⟩
  exact nlt (clopen_price (fiberR _ _ _ _ n _) (fiberL _ _ _ _ n _)
    (u.sub (fun s t => (event_iff _ _ _ _ _ _).mpr ⟨n,t⟩))) p

theorem lower_strict (v : Brackets g) (d₀ : Lower g h m n) (p : stretch a n < stretch m q) :
    BoundAt (Chart.record g) (coordinate h) 1 a q := by
  let t := stretch (pow n) q
  apply (Rounding.lt_iff v _ _ _).mpr
  refine ⟨t,(split_lt _ _).resolve_right ?_⟩
  intro e
  have b := ll (d₀ t) (stretch_mono n (v.narrow h t))
  have c := ll (stretch_mono t (Sle.mpr p)) (by rw [stretch_swap m q];exact stretch_mono q b)
  rw [up_unit,stretch_swap a n,up_unit,stretch_add,stretch_swap _ n q] at c
  exact nlt (drop_add (ll c (monoL _ (stretch_mono _ e)))) (depth_large t)

theorem bound_above (v : Family E lev b g) (x : Real M)
    (u : Above E b (Chart.record g) h x a q) :
    BoundAt (Chart.record (limit g x)) (coordinate h) 1 a q := by
  obtain ⟨n,t⟩ := u
  exact lower_strict (limit_brackets v.valid v.cube x) (dominates_everywhere v h n x) t

theorem fixed_m_thin (u : Trim E lev) (b : Real M) (v : Brackets g) (w : Cube g)
    (h : N M) (m : Real M) :
    Thin (fun y => Event E b (Chart.record g) h (join m (pairPart y)) (seedPart y)) (lev h) := by
  let P := fun n y => Fiber E b (Chart.record g) h n (join m (pairPart y)) (seedPart y)
  have d : ChoiceDef M P := fun n y => trialD E (RV.const _) (RV.const _) (Num.const _) n
    (((RV.const _).join (pairD y)).join (seedD y))
  have l (n) : Local (ev n) (P n) := by
    intro x y e
    have p := pair_agree e (refl _)
    have a := seed_agree e (refl _)
    have c := join_local (x:=m) (y:=m) (fun _ _ => rfl) p
    exact trialL _ _ _ _ _ _ _ ((join_local (c.mono (leP _ _)) a).mono (leP _ _))
  have r : nested P := fun l _ => trial_mono l (fun _ _ t => t) _
  have e (n) : Thin (P n) (lev h) := by
    have z : Region M (P n) := fun x => d (Num.const _) x
    apply Reading.clopen_thin z (l n)
    apply fubini z (l n) seedPart pairPart (fun s x => join x s) seedD pairD
      (fun y x => x.join y) split_join (fun a b => join_local b a)
    intro s
    simp only [P,pair_join,seed_join]
    exact u b g v w h m s n
  exact (union_price d r (fun n => (l n).overt) e).sub
    (fun x => (event_iff _ _ _ _ _ _).mp)

end FirstJump.Majorants.Internal

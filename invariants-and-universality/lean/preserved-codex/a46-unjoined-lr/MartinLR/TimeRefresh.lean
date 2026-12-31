import MartinLR.TimeAverage
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Time
open Classical Computes Hyp
open FirstJump.Majorants.Internal
open FirstJump.Majorants.Internal.L2 (list)
open FirstJump.Internal.Shifted (tables AE)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution MartinLR.Rates
open MartinLR.Recovery.Hidden
open FirstJump.Coding.Internal
open Rounding (distance distance_symm to_distance)
open RR.Internal.Listing.Lottery.Grid (digit digit_get digitD draw_design)
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M}
variable {a b c d e i j n q g w k l p h L B d' k' : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K I₁ I₂ I₃ I₄ I₅ : Γ → N M}
variable {f u₀ t₀ : Fn M} {K₀ : Real M} {v₀ : Full K₀}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
variable {G V : Real M → N M} {H : N M → Real M → N M → Fn M}
set_option maxHeartbeats 600000
set_option maxRecDepth 5800
variable {a' b' : N M}

theorem avgD {T : Γ → Real M → N M} (p : N M)
    (h : Num C.up (fun z => T z.1 (atm p (asN M z.2)))) :
    Num C (fun z => avg p (T z)) := Energy.massD (list p) (f:=T) h

theorem refreshed_mean (a : Measured G) (w : Window (ev (ev p)) G) (h : j ≤ p) :
    avg (ev (ev p)) (refreshed p j G) = stretch (avg (ev (ev p)) G) p := by
  rw [triple (refreshedM a p j) (refreshedW w j),triple a w]
  have eq (s r : Real M) : avg p (unpack (refreshed p j G) s r) =
      stretch (avg p (unpack G s r)) p := by
    have b : Measured (unpack G s r) :=
      fun t => a (((RV.const r).join t).join (RV.const s))
    have y : Window p (unpack G s r) := fun _ _ v =>
      w _ _ (join_local (join_local (fun _ _ => rfl) v) (fun _ _ => rfl))
    have e : unpack (refreshed p j G) s r = Energy.cond (list p) (unpack G s r) j := by
      funext t
      unfold unpack refreshed refresh
      simp only [pair_join,seed_join]
      rfl
    rw [e]
    exact splice s b y h
  have y (s : Real M) : Measured (fun r => avg p (unpack G s r)) := by
    intro Γ A X r
    refine avgD (C:=A) p (T:=fun z => unpack G s (X z)) ?_
    exact a ((r.up.join (pointD (list p) (Num.norm (V.last A)))).join (RV.const s))
  have b : Measured (fun s => avg p (fun r => avg p (unpack G s r))) := by
    intro Γ A X s
    refine avgD (C:=A) p (T:=fun z r => avg p (unpack G (X z) r)) ?_
    refine avgD (C:=A.up) p (T:=fun z => unpack G (X z.1) (atm p (asN M z.2))) ?_
    exact a (((pointD (list p) (Num.norm (V.last A)).up).join (pointD (list p) (Num.norm (V.last A.up)))).join s.up.up)
  rw [←avg_scale b (ev p) p]
  apply congrArg (avg (ev p))
  funext s
  rw [←avg_scale (y s) p p]
  apply congrArg (avg p)
  exact funext (eq s)

theorem evenAt (x y : Real M) (i : N M) : bit (join x y) (ev i) = bit x i := (join_spec _ _ _).1
theorem oddAt (x y : Real M) (i : N M) : bit (join x y) (S (ev i)) = bit y i := (join_spec _ _ _).2

theorem swap_patch (b : l ≤ j) (r x t : Real M) :
    refresh j (patch l r x) t = patch l r (refresh j x t) := by
  apply Real.by_bit
  intro i
  rcases parity i with ⟨k,rfl|rfl⟩
  · rw [patch_bit,refresh,refresh,evenAt,evenAt]
    rcases parity k with ⟨k,rfl|rfl⟩
    · rw [evenAt,evenAt,pair_bit,pair_bit,pair_bit,pair_bit,patch_bit]
    rw [oddAt,oddAt,patch_bit,patch_bit,seed_bit,seed_bit,pair_bit,
      pair_bit,patch_bit]
    by_cases c : k < j
    · rw [ite_eq_left c,ite_eq_left c]
    have d : ¬ev (S (ev k)) < l := fun u => c (llt (ll (leP ..)
      (ll (le_of_lt (next _)) (leP ..))) (tll u b))
    rw [ite_eq_right d,ite_eq_right d,ite_eq_right c]
  rw [patch_bit,refresh,refresh,oddAt,oddAt,seed_bit,seed_bit,patch_bit]

theorem refreshed_cond (a : Measured G) (w : Window (ev (ev p)) G) (h : j ≤ p)
    (b : l ≤ j) (r : Real M) :
    Energy.cond (list (ev (ev p))) (refreshed p j G) l r =
      stretch (Energy.cond (list (ev (ev p))) G l r) p := by
  have y := refreshed_mean (G:=fun x => G (patch l r x))
    (fun x => a (patchD (Num.const _) (RV.const _) x)) (fun _ _ u => w _ _ (patch_agree _ _ u)) h
  unfold refreshed at y ⊢
  unfold Energy.cond
  refine Eq.trans ?_ y
  apply congrArg (Energy.mass (list (ev (ev p))))
  funext u
  apply congrArg (avg p)
  funext t
  rw [swap_patch b]

theorem cond_bound (a : Measured G) (w : Window p G) (l : N M) (r : Real M) :
    Energy.cond (list p) G l r ≤ stretch (avg p G) l := by
  apply D.ind (r:=fun l => Energy.cond (list p) G l r ≤ stretch (avg p G) l) _ _ _ l
  · let i := Num.norm (V.root M)
    exact (condD (list p) a i (RV.const _)).le (stretchD (Num.const _) i)
  · rw [cond_zero,stretch_zero];exact refl _
  intro i h
  rw [stretch_s]
  have e := pair_cond (list p) a w i r
  apply ll (leP _ (Energy.cond (list p) G (S i) (Energy.flip i r)))
  rw [e]
  exact sum_mono h h

end MartinLR.Time

import MartinLR.RateCuts
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Rates
open Classical Computes
open FirstJump.Coding.Internal (v vd vD vdD Clock pos limit_local agree_limit clock)
open FirstJump.Majorants.Internal
open FirstJump.Internal.Shifted (tables join_window)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution Hyp MartinLR.Signed
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M} {a b d e i j n q g w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f : Fn M} {K₀ : Real M} {v₀ : Full K₀} {J₀ : Weighted.Catalog x}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open Weighted (Process Ordering outcome leafOrder projected scaledHist)
variable {A B : N M} {c : Coins A} {b₀ : Coins B} {G : Real M → N M} {H : Process M}
open Weighted (aligned keyAt Catalog dataRow)
open FirstJump.Coding.Internal (wordsD stage_local)
variable {I₁ I₂ I₃ I₄ I₅ : Γ → N M}
open FirstJump.Minima.Internal (accessSelf)
open Rounding (distance)
open MartinLR.Tables MartinLR.Recovery.Hidden
open FirstJump.Internal.Shifted (AE)
open RR.Internal.Reading
variable {d' k' L : N M} {T R : Fn M} {I₆ I₇ : Γ → N M}

variable {U : Real M}

theorem cut_time (c : UniformRows (cuts Δ f e) (Kept U j)) (n : N M) :
    UniformRows (fun t m => Temporal Δ f e m n t) (Kept U j) := by
  intro t
  simpa only [cuts,lo_cp,hi_cp,true_and,ne_eq,not_true_eq_false,false_and,or_false] using
    c (cp 0 (cp n t))

theorem cut_grid (c : UniformRows (cuts Δ f e) (Kept U j)) (n d : N M) :
    UniformRows (fun t m => Spatial Δ f e m n d t) (Kept U j) := by
  intro t
  simpa only [cuts,lo_cp,hi_cp,sn,false_and,ne_eq,not_false_eq_true,true_and,false_or] using
    c (cp (S 0) (cp n (cp d t)))

theorem time_uniform (h : Data F v₀ E i u β Δ) (a : Clock f)
    (c : UniformRows (cuts Δ f e) (Kept U j))
    (b : ∀ m, Kept U j m → Settles Δ f e m) (n : N M) :
    ∃ d, ∀ m, Kept U j m → Temporal Δ f e m n d := by
  apply compact_cut (fun t m => temporalD h a e m (Num.const n) t)
    _ (cut_time c n) (fun m v => b m v n)
  exact fun l _ z d p => z d (ll l p)

theorem grid_uniform (h : Data F v₀ E i u β Δ) (a : Clock f)
    (c : UniformRows (cuts Δ f e) (Kept U j))
    (b : ∀ m, Kept U j m → Temporal Δ f e m n d) :
    ∃ q, ∀ m, Kept U j m → Spatial Δ f e m n d q := by
  apply compact_cut (fun t m => spatialD h a e m (Num.const n) (Num.const d) t)
    _ (cut_grid c n d) (fun m v => b m v d (refl _))
  exact fun l _ z k p => z k (ll l p)

theorem choose_natural {P : N M → N M → Prop}
    (v : ∀ {Γ : Type u} {C : Ctx M Γ} {I J : Γ → N M},
     Num C I → Num C J → D C (fun z => P (I z) (J z)))
    (p : ∀ i, ∃ j, P i j) : ∃ s : Fn M, Inside s ∧ ∀ i, P i (s i) := by
  let s : Fn M := fun i => IU823FO.pick 0 (Machine.Smallest (P i))
  refine ⟨s,?_,fun i => ?_⟩
  · apply graph_exists
    apply Num.pick (r:=fun z => Machine.Smallest (P (asN M z)))
    let i := (Num.norm (V.root M)).up
    let j := Num.norm (V.last (base M))
    apply D.and (v i j)
    apply D.allN
    let k := Num.norm (V.last (base M).up)
    exact (k.lt j.up).imp (v i.up k).neg
  obtain ⟨y,t⟩ := Machine.least (P:=P i) (v (Num.const i) (Num.norm (V.root M))) (p i)
  have w : s i = y := IU823FO.pick_spec t (fun _ q => q.eq t)
  rw [w]
  exact t.1

/-- Both rates are coded on a pair of the compact-piece index with
the requested cylinder parameters. No reference to an actual mark
appears in either of the resulting functions. -/
theorem rates (ad : AD M) (h : Data F v₀ E i u β Δ) (a : Clock f)
    (p : AE (Settles Δ f e)) :
    ∃ U T R, IU8114.Budget U ∧ Inside T ∧ Inside R ∧
      ∀ j m, Kept U j m → ∀ n, AllLater Δ f e m n (T (cp j n)) (R (cp j n)) := by
  obtain ⟨U,b,c⟩ := lusin_test (G:=fun _ m => ¬ Settles Δ f e m)
    ad (cutsD h a e) (fun _ m => (settlesD h a e m).neg) (fun _ => p _)
  obtain ⟨T,t,l⟩ := choose_natural (P:=fun i d => ∀ m, Kept U (lo i) m →
    Temporal Δ f e m (hi i) d) (@fun _ C _ _ i d => allR (by
      let m := RV.view (V.last C)
      exact (openD (RV.const _) i.lo.up m).neg.imp (temporalD h a e m i.hi.up d.up)))
      (fun i => time_uniform h a (c (lo i)).1 (fun m v => not_not.mp ((c _).2 m v)) _)
  obtain ⟨R,r,z⟩ := choose_natural (P:=fun i q => ∀ m, Kept U (lo i) m →
    Spatial Δ f e m (hi i) (T i) q) (@fun _ C _ _ i q => allR (by
      let m := RV.view (V.last C)
      exact (openD (RV.const _) i.lo.up m).neg.imp
        (spatialD h a e m i.hi.up ((FnV.fixed t).call i).up q.up)))
      (fun i => grid_uniform h a (c (lo i)).1 (l i))
  refine ⟨U,T,R,b,t,r,fun j m v n => ?_⟩
  have y := z (cp j n) m
  rw [lo_cp,hi_cp] at y
  exact y v _ (refl _)

end MartinLR.Rates

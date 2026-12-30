import FirstJump.Internal.Estimates.Decode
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
open FirstJump.Coding.Internal RR.Internal.Reading
variable {H : N M → Real M → N M → Fn M}
variable {T Z : Real M → Real M} {t : Frame M} {q : Selector M}
  {n d k : N M} {x : Real M} {a : Dyad M}
open FirstJump.Scalar.Internal FirstJump.Majorants.Internal
variable {G : Real M → Fn M} {β : Real M → Real M} {row lev : Fn M}
  {E X Y W : Real M} {ℓ : N M}
open RR.Internal RR.Internal.Cubical

variable {r m j : N M}
open FirstJump.Coding.Internal (plan)

open FirstJump.PackedInternal (read selected exponent selected_iff)
open FirstJump.Internal.Shifted (Selection tables chartRow chartRow_in lev_chartRow)
open FirstJump.SlackInternal (two)
variable {F : Real M → M.obj} {f C τ μ : Real M → Real M}
  {p a z : N M} {I : Γ → N M} {B : Real M}


theorem observation_cover {V : Real M → Prop} (p : Fn M) (i : N M)
    (h : Thin V (plus two (p i))) :
    ∃ W, (∀ x, V x → OpenAt W i x) ∧ ¬MassInternal.Above W p i 1 two := by
  let b := plus two (p i)
  obtain ⟨E,v,e⟩ := h
  obtain ⟨W,w⟩ := mark_set (M:=M) (fun _ z => Mark E b z)
    (IU821FO.markD (RV.const E) (Num.const b) (Num.norm (IU823FO.V.root M)).hi)
  have g : Thin (OpenAt W i) b := by
    refine ⟨E,v,?_⟩
    rintro x ⟨t,j,u⟩
    exact ⟨t,(w i t).mp j,u⟩
  refine ⟨W,fun x z => ?_,?_⟩
  · obtain ⟨t,j,u⟩ := e _ z
    exact ⟨t,(w i t).mpr j,u⟩
  rintro ⟨n,l⟩
  exact nlt (clopen_price (stageR W i n) (stageL W i n)
    (g.sub (fun x => stage_open x))) l

def scoredEvent (E : Real M) (β C : Real M → Real M) (d n : N M)
    (q : Selector M) (x X r t s u : Real M) :=
  let v' := v (plan (L2.grid (tables C) (chartRow d))) x (join r t)
  q.Hit r u ∧ Majorants.Internal.Event E (β v') (C v') (chartRow d (S n))
    (join (action X r) u) s

theorem covered_target (h : Selection F E d f β C τ μ)
    (n a b : N M) (e : representsTable a b) (x X r t s u : Real M)
    (i : InCyl s (Cyl (IU8114.sample (hi d)) (lo (hi d)))) (w : selected a r u)
    (z : ModelRecovery.target (L2.grid (tables C) (chartRow d))
        (L2.selected_event β C d) transform x X n (join r t) s u) :
    scoredEvent E β C d n (asSelector a b) x X r t (Exit.tail s (lo (hi d))) u := by
  let y := v (plan (L2.grid (tables C) (chartRow d))) x (join r t)
  change L2.selected_event β C d n y s (transform (leftTape (join r t)) X) u at z
  rw [left_join] at z
  have p := (L2.selected_on_prefix h n y s (transform r X) u (agreeCyl i)).mp z
  unfold L2.clipped at p
  rw [h.chart] at p
  exact ⟨live_hit e w,p⟩

end FirstJump.Internal.Estimates

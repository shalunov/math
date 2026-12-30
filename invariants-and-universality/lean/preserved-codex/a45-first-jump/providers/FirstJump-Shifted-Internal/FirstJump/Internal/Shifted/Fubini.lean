import FirstJump.Internal.Shifted.FinitePrice
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open Reading RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
variable {P Q : Real M → Prop} {n b d l : N M} {r s t u : Real M}


variable {W : Real M}

theorem single_section (rev : Bool) (h : Thin P (plus b d)) :
    Thin (costly rev P b) d := by
  obtain ⟨B,w,u⟩ := h
  let H := fun n => stage B (plus b d) (ev n)
  have a : ChoiceDef M H := fun n x => stageD (RV.const _) (Num.const _) (n.add n) x
  have m : nested H := fun t _ => stage_mono (sum_mono t t) _
  have l (n) : Local (ev n) (H n) := stageL _ _ _
  let Z := fun n => costly rev (H n) b
  have p : ChoiceDef M Z := fun n x => costlyD rev a n (Num.const _) x
  have g : nested Z := fun t _ c v => c (v.sub fun _ => m t _)
  have z (n) : Thin (Z n) d := by
    apply finite_lower rev (stageR _ _ _) (l n)
    exact ⟨B,w,fun r => stage_open r⟩
  apply (union_price p g (fun n => (costlyL rev (l n) b).overt) z).sub
  intro x t
  apply Classical.byContradiction
  intro f
  apply t
  let Y := fun n => part rev (H n) x
  have j : ChoiceDef M Y := fun n y => a n (weaveD rev (RV.const _) y)
  apply (union_price j (fun t _ => m t _) (fun n => (partL rev (l n) x).overt)
    (fun n => not_not.mp (fun v => f ⟨n,v⟩))).sub
  intro y h
  obtain ⟨n,k⟩ := (covered ..).mp (u _ h)
  exact ⟨n,stage_mono (leP _ _) _ k⟩

theorem fubini_out (rev : Bool) (ad : AD M) (p : Region M P) (t : AE P) :
    AE (fun x => AE (part rev P x)) := by
  let Q := fun x => ¬ P x
  let H := fun j => costly rev Q j
  have d : ChoiceDef M H := fun n x =>
    costlyD (H:=fun _ => Q) rev (fun _ t => (p t).neg) (Num.const 0) n x
  intro k
  apply (thin_sum (k:=k) ad d (fun i => single_section rev (t _))).sub
  exact fun _ y => Classical.not_forall.mp y

theorem eventually_small (rev : Bool) (x : Real M)
    (h : Thin (part rev (fun z => ¬OpenAt W 0 z) x) b) :
    ∃ n, Thin (part rev (leftIn W (ev n)) x) b := by
  obtain ⟨B,u,r⟩ := h
  let H := fun n y => stage B b n y ∨ stage W 0 (ev n) (weave rev x y)
  have d : ChoiceDef M H := fun i y => (stageD (RV.const _) (Num.const _) i y).or
    (stageD (RV.const _) (Num.const _) (i.add i) (weaveD rev (RV.const _) y))
  have l (n) : Local n (H n) := fun _ _ v t =>
    t.imp (stageL _ _ _ _ _ v) (stageL _ _ _ _ _ (weave_agree rev (fun _ _ => rfl) v))
  have m : nested H := fun t _ v => v.imp (stage_mono t _) (stage_mono (sum_mono t t) _)
  have j (y) : ∃ n, H n y := by
    by_cases v : OpenAt W 0 (weave rev x y)
    · obtain ⟨n,g⟩ := (covered ..).mp v
      exact ⟨n,.inr (stage_mono (leP _ _) _ g)⟩
    obtain ⟨n,g⟩ := (covered ..).mp (r _ v)
    exact ⟨n,.inl g⟩
  obtain ⟨n,w⟩ := bounded_stage d l (fun _ _ t => m t) j
  exact ⟨n,B,u,fun y z => stage_open y ((w y).resolve_right z)⟩

theorem closed_sections (rev : Bool) (t : Thin (costly rev (fun z => ¬OpenAt W 0 z) (S b)) (S b)) :
    Thin (fun z => ¬OpenAt W 0 z) b := by
  obtain ⟨B,u,r⟩ := t
  let G := fun n => leftIn W (ev n)
  let H := fun n x => stage B (S b) n x ∨ ¬ costly rev (G n) (S b) x
  have q : ChoiceDef M G := fun i y => (stageD (RV.const _) (Num.const _) (i.add i) y).neg
  have d : ChoiceDef M H := fun i y => (stageD (RV.const _) (Num.const _) i y).or
    (costlyD rev q i (Num.const _) y).neg
  have l (n) : Local n (H n) := fun _ _ v t =>
    t.imp (stageL _ _ _ _ _ v) ((costlyL rev (leftL _ _) _).neg _ _ v)
  have m : nested H := by
    intro i j e x w
    exact w.imp (stage_mono e _) fun a z =>
      a fun v => z (v.sub fun _ p y => p (stage_mono (sum_mono e e) _ y))
  have j (x) : ∃ n, H n x := by
    by_cases v : Thin (part rev (fun z => ¬OpenAt W 0 z) x) (S b)
    · obtain ⟨n,g⟩ := eventually_small rev x v
      exact ⟨n,.inr fun f => f g⟩
    obtain ⟨n,g⟩ := (covered ..).mp (r _ v)
    exact ⟨n,.inl g⟩
  obtain ⟨n,w⟩ := bounded_stage d l (fun _ _ t => m t) j
  have v : Thin (stage B (S b) n) (S b) := ⟨B,u,fun x => stage_open x⟩
  apply (finite_upper rev (leftR W (ev n)) (leftL _ _) (stageR _ _ _) (stageL _ _ _) v
    (fun x h => not_not.mp ((w x).resolve_left h))).sub
  exact fun x h p => h (stage_open x p)

theorem fubini_in (rev : Bool) (ad : AD M) (p : Region M P)
    (t : AE (fun x => AE (part rev P x))) : AE P := by
  intro k
  apply from_closed ad (fun a => (p a).neg)
  intro W w
  apply closed_sections rev
  apply (t _).sub
  exact fun _ h y => h ((y _).sub fun _ z => w _ z)

theorem fubini (rev : Bool) (ad : AD M) (p : Region M P) :
    AE P ↔ AE (fun x => AE (part rev P x)) :=
  ⟨fubini_out rev ad p, fubini_in rev ad p⟩

end FirstJump.Internal.Shifted

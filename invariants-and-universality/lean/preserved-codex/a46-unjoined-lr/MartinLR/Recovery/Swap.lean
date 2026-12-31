import MartinLR.Recovery.Marks
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift

theorem turn_le (p : Region M P) (l : Local (ev n) P) :
    size (fun z => P (turn z)) (ev n) ≤ size P (ev n) := by
  let f := fun w => Cyl (turn (sample w)) (ev n)
  have c : Inside f := graph_exists
    (cylD (turnD (sampleD (Num.norm (V.root M)))) (Num.const _))
  have a : Region M (fun z => P (turn z)) := fun z => p (turnD z)
  have b : Local (ev n) (fun z => P (turn z)) := fun _ _ e => l _ _ (turnAgree e)
  apply (size_card a _).le (size_card p _) c
  · exact fun _ h => ⟨_,rfl,((slice_iff b _).mp h).2⟩
  intro i k u v e
  apply canonical_agree ((slice_iff b _).mp u).1 ((slice_iff b _).mp v).1
  have t : Agree (turn (sample i)) (turn (sample k)) (ev n) :=
    agreeCyl (by unfold f at e;rw [e];exact own _ _)
  simpa only [turn_turn] using turnAgree t

theorem turn_size (p : Region M P) (l : Local (ev n) P) :
    size (fun z => P (turn z)) (ev n) = size P (ev n) := by
  apply anti (turn_le p l)
  have b : Local (ev n) (fun z => P (turn z)) := fun _ _ e => l _ _ (turnAgree e)
  simpa only [turn_turn] using turn_le (P:=fun z => P (turn z)) (fun z => p (turnD z)) b

theorem turn_thin (u : Thin P k) : Thin (fun z => P (turn z)) k := by
  obtain ⟨B,d,h⟩ := u
  let T := fun n z => stage B k n (turn z)
  have a : ChoiceDef M T := fun n z => stageD (RV.const _) (Num.const _) n (turnD z)
  have b : nested T := fun e _ => stage_mono e _
  have l (n) : Local (ev n) (stage B k n) := fun _ _ w =>
    stageL _ _ _ _ _ (w.mono (leP ..))
  have j (n) : Local (ev n) (T n) := fun _ _ e => l n _ _ (turnAgree e)
  have t (n) : Thin (T n) k := by
    apply clopen_thin (fun z => a (Num.const _) z) (j n)
    unfold T
    rw [turn_size (stageR _ _ _) (l n)]
    exact clopen_price (stageR _ _ _) (l n) ⟨B,d,fun _ s => stage_open _ s⟩
  exact (union_price a b (fun n => (j n).overt) t).sub fun _ g => (covered ..).mp (h _ g)

theorem swap_fair :
    Thin (fun z => P (turn z)) k ↔ Thin P k :=
  ⟨fun t => by simpa only [turn_turn] using turn_thin t,turn_thin⟩

theorem swap_ae : AE (fun z => P (turn z)) ↔ AE P :=
  ⟨fun t k => (swap_fair (P:=fun z => ¬P z)).mp (t k),fun t k => turn_thin (t k)⟩

theorem swap_mlr : MartinLof x (turn r) ↔ MartinLof x r := by
  obtain ⟨a,b,rfl⟩ := join_surj r
  simp only [turn,even_join,odd_join]
  exact vanLambalgen.trans vanLambalgen_rev.symm

end MartinLR.Recovery

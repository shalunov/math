import IU823FusionFO
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}
namespace Fusion
variable {s v : Fn M}

theorem invariant (hs : Inside s) (hv : Inside v) (n : N M) :
    lo (cur s v n) = len s v n ∧ Pre (cur s v n) (pool s (len s v n)) := by
  have ha := first_in hs hv
  have hb := second_in hs hv
  apply D.ind (r:=fun i => lo (cur s v i) = len s v i ∧
    Pre (cur s v i) (pool s (len s v i))) _ _ _ n
  · obtain ⟨_,d⟩ := (cur_in hs hv).repr
    obtain ⟨_,e⟩ := (len_in hs hv).repr
    obtain ⟨_,f⟩ := (pool_in hs).repr
    rw [d,e,f]; fpure
  · have c : cur s v 0 = pool s 0 := by
      rw [cur,word_zero ha hb,first,h0 hs hv,initial hs]
    have l : len s v 0 = lo (pool s 0) := by rw [len,state_zero hs hv,hi_cp]
    rw [c,l]
    exact ⟨rfl,(chain hs).mono (zle _)⟩
  intro i ih
  have c : cur s v (S i) = pool s (S (index s v i)) := by
    unfold cur
    rw [word_s ha hb,show first s v (S i) = s (cp (S i)
        (cp (hist s v i) (cp (first s v i) (second s v i)))) by
        rw [first,hist_succ hs hv]]
    exact task hs ih.2 i (hist s v i) (v i)
  have l : len s v (S i) = lo (pool s (S (index s v i))) := by
    rw [len,next_state hs hv,hi_cp]
  rw [c,l]
  exact ⟨rfl,(chain hs).mono ((chain hs).size _)⟩

theorem fused (hs : Inside s) (hv : Inside v) :
    input (first s v) (second s v) = common s := by
  have ha := first_in hs hv
  have hb := second_in hs hv
  apply Real.by_bit
  intro i
  have h := (prePut _ _).trans (invariant hs hv (S i)).2
  have l := tll (next i) ((words ha hb).size (S i))
  rw [read_bit ha hb l,common,(limitIn hs).bit_tape,
    (chain hs).readout (tll l h.1),h.2 i l]

theorem given (hs : Inside s) (b : Real M) :
    witness (second s (bit b)) = b := by
  apply Real.by_bit
  intro i
  unfold witness
  rw [((second_in hs (bitIn b)).response).bit_tape,response,second,move,pad,hi_cp,bit_bool]

end Fusion
open Fusion

theorem noI (I : Real M → M.obj)
    (eventual : ∀ r : Real M, ∃ b : Real M, ∀ x, TLe b x → M.mem (degree r) (I x))
    (s : Fn M) (hs : Inside s)
    (win : ∀ p q : Fn M, Inside p → Inside q →
      (∀ n, p n = s (cp n (history p q n))) → bad I p q) : False := by
  obtain ⟨b,hb⟩ := eventual (common s)
  have hv := bitIn b
  obtain ⟨x,hx,hn⟩ := win _ _ (first_in hs hv) (second_in hs hv) (follows hs hv)
  rw [given hs] at hx
  rw [fused hs hv] at hn
  exact hn (hb x hx)
end IU823FO

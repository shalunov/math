import FirstJump.Transfer.Internal.Hit

/-! Literal containment for two actual relative programs in an arbitrary model. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal.Cubical
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {a b f x : Fn M} {z r y U V : Real M} {i j k m n w : N M}

/-- Every internal approximation of the target is eligible. Only the source
requires Martin-Löf randomness. The new two test codes retain their original
oracles and the same shift is used on both sides. -/
theorem transfer_names {F W : Real M} (hf : TLe y F) (hr : MartinLof y r)
    (u : Computes (bit y) a) (v : Computes (bit y) b) (ha : Name z a) (hb : Name r b)
    (p : Stream F V) (q : Stream (jump y) W) (c : ∀ j, OpenAt V j r)
    (m : ∀ j, ModNull V W j) (w : Budget W) :
    ∃ V' W' : Real M, Stream F V' ∧ Stream (jump y) W' ∧ Budget W' ∧
      ∀ j, OpenAt V' j z ∧ ∀ t, OpenAt V' j t → OpenAt W' j t := by
  obtain ⟨k,_,l⟩ := comparison u v ha hb hr
  obtain ⟨V',p',e⟩ := transport_pc k p (Computes.trans hf u) (Computes.trans hf v)
  obtain ⟨W',q',g⟩ := transport_pc k q (Computes.trans (le_jump y) u) (Computes.trans (le_jump y) v)
  refine ⟨V',W',p',q',transport_budget u v ha w g,fun j => ⟨(e _ _).mpr
    (hit u v ha hb l (c _)),fun t h => (g j t).mpr ?_⟩⟩
  exact moved_mono (A:=source (clock a b k) k) (d:=depth k)
    (fun _ => windowR _ _ _) (fun _ => windowL _ _ _) m j t ((e j t).mp h)

end FirstJump.Transfer.Internal

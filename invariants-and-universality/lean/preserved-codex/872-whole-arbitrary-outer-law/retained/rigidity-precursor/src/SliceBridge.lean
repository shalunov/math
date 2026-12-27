import SliceConjugate
import IU881Leading
namespace IU872.ZF.To823
open IU823FO Classical
noncomputable section
universe u
variable {X : Type u} {E : X → X → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
local notation "ℕₘ" => N (face z)
variable {o : Fn (face z)} {f g r t : X}

open IU881
theorem marked_relabel {D q L : X} (obj : z.model.Degrees D q L) (bad : z.model.MarkGap D q L) :
    ∃ (b : Real (face z)) (K : X), Maps (face z) (degrees (face z)) (degrees (face z)) K ∧
      (∀ t, Fair (face z) (fun y => read (face z) K (degree (IU823FO.join b y)) ≠ t)) ∧
      Fair (face z) (fun y => ¬ below (face z) (degree (IU823FO.join b y))
        (read (face z) K (degree (IU823FO.join b y)))) := by
  obtain ⟨b,Q,g,m,onto,c,u,diff,miss⟩ := marked_fair_slice z obj bad
  let v := fun x : Real (face z) => read (face z) Q x.v
  have ker (x y : Real (face z)) : v x = v y ↔ degree x = degree y := by
    obtain ⟨_,hx⟩ := real_tape z x
    obtain ⟨_,hy⟩ := real_tape z y
    exact kernel_iff z obj hx hy (c _ _ hx) (c _ _ hy)
  obtain ⟨K,mK,k⟩ := conjugate m onto ker u
  refine ⟨b,K,mK,?_,?_⟩
  · intro t
    by_cases ht : (face z).mem t (degrees (face z))
    · obtain ⟨s,rfl⟩ := (mem_degrees _).mp ht
      apply (diff (v s)).mono
      exact fun y e a => e ((k _ _).mp a)
    · apply miss.mono
      exact fun y _ a => ht (a ▸ mK.2 _ (in_degrees (IU823FO.join b y)))
  · apply miss.mono
    intro y e d
    let x := IU823FO.join b y
    obtain ⟨s,eq⟩ := (mem_degrees _).mp (mK.2 _ (in_degrees x))
    have p : TLe x s := (below_deg _ _).mp (by
      change below (face z) (degree x) (read (face z) K (degree x)) at d
      rw [eq] at d
      exact d)
    obtain ⟨_,hx⟩ := real_tape z x
    obtain ⟨_,hs⟩ := real_tape z s
    have h := order_mono z obj hx hs (c _ _ hx) (c _ _ hs) p
    have w := (k x s).mp eq
    exact e (w.symm ▸ h)
end
end IU872.ZF.To823

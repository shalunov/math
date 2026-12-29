import RR.ModelPolarization
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Energy
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {P Q : N M → Prop} {a b c d x y z w k n h t : N M} {f g : Fn M}

def half (P : N M → Prop) (n b w : N M) := Level n w ∧ P (extend w b)
def signed (P : N M → Prop) (k b w : N M) := P w ∧ bit (sample w) k = b

theorem halfD (p : LocalPred M P) (n b : N M) : LocalPred M (half P n b) :=
  fun w => (levelD (Num.const _) w).and (p (w.lo.s.cp ((Num.const _).cp w.hi)))

theorem signedD (p : LocalPred M P) (k b : N M) : LocalPred M (signed P k b) :=
  fun w => (p w).and ((bitD (sampleD w) (Num.const _)).eq (Num.const _))

theorem last_and_prior (u : Level n w) (v : b = 0 ∨ b = 1) :
    bit (sample (extend w b)) n = b ∧
      ∀ k, k < n → bit (sample (extend w b)) k = bit (sample w) k := by
  obtain ⟨r,e⟩ := child u v
  have t := agreeCyl (sample_mem (Cyl r (S n)))
  rw [← e] at t
  rw [cyl_extend] at e
  have l := extend_inj (u:=Cyl r n) ⟨r,rfl⟩ u e.symm
  have h := agreeCyl (sample_mem (Cyl r n))
  rw [l.1] at h
  exact ⟨(t n (next _)).symm.trans l.2,fun k a =>
    (t k (trans a (next _))).symm.trans (h _ a)⟩

theorem signed_last (p : LocalPred M P) (s : ∀ z, P z → Level (S n) z)
    (v : b = 0 ∨ b = 1) :
    count (signed P n b) = count (half P n b) := by
  have c := finite_level (halfD p n b) (n:=n) (fun _ y => y.1)
  apply Card.value
  apply c.map (f:=fun w => extend w b) (graph_exists (by unfold extend; fd))
    (fun _ _ h g e => (extend_inj h.1 g.1 e).1)
  intro z
  constructor
  · rintro ⟨q,e⟩
    obtain ⟨w,h,rfl|rfl⟩ := parent (s z q)
    · rw [(last_and_prior h (.inl rfl)).1] at e
      subst b
      exact ⟨w,⟨h,q⟩,rfl⟩
    rw [(last_and_prior h (.inr rfl)).1] at e
    subst b
    exact ⟨w,⟨h,q⟩,rfl⟩
  rintro ⟨w,h,rfl⟩
  exact ⟨h.2,(last_and_prior h.1 v).1⟩

theorem halves_count (p : LocalPred M P) (s : ∀ z, P z → Level (S n) z) :
    count P = plus (count (half P n 1)) (count (half P n 0)) := by
  rw [← signed_last p s (.inr rfl),← signed_last p s (.inl rfl)]
  have h (b) := finite_level (signedD p n b) (n:=S n) (fun _ q => s _ q.1)
  apply Card.value
  apply (h 1).add (h 0)
  · exact fun _ f g => nz (f.2.symm.trans g.2)
  intro z
  refine ⟨fun u => ?_,fun v => v.elim And.left And.left⟩
  have e : bit (sample z) n = 0 ∨ bit (sample z) n = 1 := by unfold bit; split <;> simp
  exact e.elim (fun x => .inr ⟨u,x⟩) (fun x => .inl ⟨u,x⟩)

theorem halves_signed (p : LocalPred M P) (s : ∀ z, P z → Level (S n) z) (l : k < n) (b : N M) :
    count (signed P k b) = plus (count (signed (half P n 1) k b))
      (count (signed (half P n 0) k b)) := by
  have eq (d : N M) (w : d = 0 ∨ d = 1) : half (signed P k b) n d = signed (half P n d) k b := by
    funext z
    apply propext
    exact ⟨fun ⟨a,c,t⟩ => ⟨⟨a,c⟩,((last_and_prior a w).2 k l).symm.trans t⟩,
      fun ⟨⟨a,c⟩,t⟩ => ⟨a,c,((last_and_prior a w).2 k l).trans t⟩⟩
  rw [halves_count (signedD p k b) (n:=n) (fun z v => s z v.1),eq 1 (.inr rfl),eq 0 (.inl rfl)]

end RR.Internal.Energy

import IU863Dovetail
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Search
open Vote Prefix
variable {P : N M → Prop} {h T m i j : N M} {r s c : Real M} {o : Fn M} {L : M.obj}

def Sound (M : Model.{u}) (P : N M → Prop) (L : M.obj) (n : N M) :=
  ∀ (r s c : Real M) (p q i j a b : N M),
    Exact P p (bit r) → Exact P q (bit s) → Entry L r s i j c a →
      (Say P p q i j n b ↔ bit c (plus a n) = b)

theorem exactD {i : Γ → N M} (d : LocalPred M P) (v : Num A i) (a : RV A x) :
    D A (fun t => Exact P (i t) (bit (x t))) := by
  unfold Exact Read Raw reg addr
  apply D.allN; apply D.allN; apply D.iff
  · apply d; fg
  exact (bitD a.up.up (Num.norm (V.last _)).up).eq (Num.norm (V.last _))

theorem soundD (d : LocalPred M P) (L : M.obj) :
    D (base M) (fun a => Sound M P L (asN M a)) := by
  unfold Sound Entry Vote.key Say tally
  apply D.allR; apply D.allR; apply D.allR
  apply D.allN; apply D.allN; apply D.allN; apply D.allN; apply D.allN; apply D.allN
  apply D.imp; · apply exactD d <;> jl
  apply D.imp; · apply exactD d <;> jl
  apply D.imp; · jl
  apply D.iff; · apply d; jl
  jl

/-- Correct answers at every depth. A true descent and a numerically
certified ballot meet at a shared child even when other programs
diverge. No bound on their running times is supplied to the decoder. -/
theorem sound (d : LocalPred M P) (u : Universal o P)
    (v : Complete h T m P) (e : Coherent h T m L) (n : N M) : Sound M P L n := by
  apply D.ind (r:=Sound M P L) (soundD d L) _ _ n
  · intro r s c p q i j a b x y t
    rw [v,ballot_zero,p0,(e _ _ _ _ _ _ t).1]
  intro n ih r s c p q i j a b x y t
  rw [v,ballot_succ x y,ps,← sp]
  have z := (e _ _ _ _ _ _ t).2
  constructor
  · intro f
    obtain ⟨k,l,r',s',w,g,b'⟩ := overlap f z
    exact (ih _ _ _ _ _ _ _ _ _ (u.child d x w) (u.child d y g) b').mp l
  intro g
  apply z.map
  rintro k _ ⟨r',s',w,t',b'⟩
  exact (ih _ _ _ _ _ _ _ _ _ (u.child d x w) (u.child d y t') b').mpr g

theorem payload_computes (v : Payload h T m r s i j c) : TLe c (join r s) := by
  obtain ⟨L,g,t⟩ := v
  have d := bitIn (join r s)
  have u := answer_machine d h T m
  apply (rules_pos d h T m).output (v:=tally (cp 0 0) (cp 0 1) i j)
  · unfold tally; repeat' ucalc
  intro n y
  have a := sound (answer_forms d h T m) u (answer_complete d h T m) g n
    r s c _ _ _ _ _ y u.left u.right t
  rw [zp] at a
  exact a

theorem no_uncomputed (M : Model.{u}) (h T m : N M) : ¬Uncomputed M h T m := by
  rintro ⟨_,_,_,_,_,_,v,_,d⟩
  exact d (payload_computes v)

end Search

end IU863.Labels
end

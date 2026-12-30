import FirstJump.Internal.Estimates.Dyad

/-! A precision request of k means 2⁻ᵏ, with k in the model. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
namespace Dyad
variable {a b c d : Dyad M} {k p i j : N M}

theorem next_tail (c d : N M) : (⟨ev c,S d⟩ : Dyad M).At d c := by
  change stretch (plus c c) d = stretch c (S d)
  rw [stretch_add,stretch_s]

theorem halves (c d : N M) :
    (⟨c,d⟩ : Dyad M) + ⟨ev c,S d⟩ ≤ ⟨ev c,d⟩ :=
  (((own (⟨c,d⟩ : Dyad M)).add (next_tail c d)).le (own (⟨ev c,d⟩ : Dyad M))).mpr (refl _)

theorem halves' (c d : N M) :
    (⟨ev c,d⟩ : Dyad M) ≤ ⟨c,d⟩ + ⟨ev c,S d⟩ :=
  ((own (⟨ev c,d⟩ : Dyad M)).le ((own (⟨c,d⟩ : Dyad M)).add (next_tail c d))).mpr (refl _)

theorem two_halves (k : N M) : unit (S k) + unit (S k) ≤ unit k := by
  have u : (unit k).At (S k) (ev 1) := by
    change stretch 1 (S k) = stretch (plus 1 1) k
    rw [stretch_s,stretch_add]
  exact (((own _).add (own _)).le u).mpr (refl _)

theorem larger (t : N M) : t < pow t := by
  apply D.ind (r:=fun i => i < pow i) _ _ _ t
  · let i := Num.norm (V.root M)
    exact i.lt (stretchD (Num.const 1) i)
  · exact pow_pos _
  intro i h
  change S i < stretch 1 (S i)
  rw [stretch_s]
  exact llt (Sle.mpr h) (by simpa only [p0,pow] using strictR (pow i) (pow_pos i))

theorem stretch_ge (a n : N M) : a ≤ stretch a n := by
  apply D.ind (r:=fun i => a ≤ stretch a i) _ _ _ n
  · exact (Num.const _).le (stretchD (Num.const _) (Num.norm (V.root M)))
  · rw [stretch_zero];exact refl _
  intro i h
  rw [stretch_s]
  exact ll h (leP _ _)

theorem decrease {d n : N M} (c : N M) (h : d ≤ n) :
    (⟨c,n⟩ : Dyad M) ≤ ⟨c,d⟩ := by
  obtain ⟨v,rfl⟩ := apart h
  change stretch c d ≤ stretch c (plus d v)
  rw [stretch_assoc]
  exact stretch_ge _ _

theorem vanishes {c n k : N M} (h : plus c k ≤ n) :
    (⟨c,n⟩ : Dyad M) < unit k := by
  apply le_lt (decrease c h)
  change stretch c k < stretch 1 (plus c k)
  rw [stretch_assoc]
  exact stretch_lt _ (larger _)

theorem split_gap {a b c d : Dyad M}
    (h : a < b) (g : c ≤ d) : a+c < b+d :=
  le_lt (le_le (mono (le_self _) g) (swap _ _))
    (lt_le (add_lt h _) (swap _ _))

theorem combine {a b c d : Dyad M} (h : a ≤ b) (g : c ≤ d) :
    a+c ≤ d+b := le_le (mono h g) (swap _ _)

theorem rotate (a b c : Dyad M) : (a+b)+c ≤ b+(a+c) :=
  le_le (mono (swap _ _) (le_self _)) (assoc _ _ _)

theorem rotate' (a b c : Dyad M) : a+(b+c) ≤ b+(a+c) :=
  le_le (assoc' _ _ _) (rotate _ _ _)

theorem squeeze {a b c d t v : Dyad M} (h : a+(t+d) ≤ b+c)
    (u : b ≤ v+t) : a+d ≤ v+c := by
  apply sub_le (c:=t)
  exact le_le (rotate' _ _ _) (le_le h (le_le (mono u (le_self _)) (rotate _ _ _)))

theorem gap {a b : Dyad M} (h : a < b) : ∃ k, a+unit k < b := by
  obtain ⟨r,x,y,u,v⟩ := common₂ a b
  have t := (u.lt v).mp h
  have U : a.At (S r) (ev x) := by
    have e := u.up 1
    simpa only [show (1:N M) = S 0 from rfl,ps,p0,stretch_s,stretch_zero,ev] using e
  have V : b.At (S r) (ev y) := by
    have e := v.up 1
    simpa only [show (1:N M) = S 0 from rfl,ps,p0,stretch_s,stretch_zero,ev] using e
  refine ⟨S r,((U.add (own (unit (S r)))).lt V).mpr ?_⟩
  change plus (plus x x) (S 0) < plus y y
  rw [add_assoc,ps,p0]
  exact llt (monoR _ (Sle.mpr t)) (by rw [comm x]; exact strictR _ t)

def Valid (A : Ctx M Γ) (f : Γ → Dyad M) : Prop :=
  Num A (fun z => (f z).num) ∧ Num A (fun z => (f z).exp)

namespace Valid
variable {f g : Γ → Dyad M}
theorem const (q : Dyad M) : Valid A (fun _ => q) := ⟨Num.const _,Num.const _⟩
theorem plusD (h : Valid A f) (v : Valid A g) : Valid A (fun z => f z + g z) :=
  ⟨(stretchD h.1 v.2).add (stretchD v.1 h.2),h.2.add v.2⟩
theorem le (h : Valid A f) (v : Valid A g) : D A (fun z => f z ≤ g z) :=
  (stretchD h.1 v.2).le (stretchD v.1 h.2)
theorem lt (h : Valid A f) (v : Valid A g) : D A (fun z => f z < g z) :=
  (stretchD h.1 v.2).lt (stretchD v.1 h.2)
end Valid
end Dyad
end FirstJump.Internal.Estimates

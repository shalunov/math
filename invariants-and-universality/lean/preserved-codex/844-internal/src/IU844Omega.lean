import IU844Basics
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {w a b c : M}
set_option maxHeartbeats 2400000

theorem Succ.mem (s : Succ a b) : a ∈ᵐ b := (s a).2 (.inr rfl)
theorem Succ.sub (s : Succ a b) : Sub a b := fun x hx => (s x).2 (.inl hx)

namespace ZF
variable (zf : ZF M)
include zf

theorem emptyUnique {x y : M} (hx : EmptySet x) (hy : EmptySet y) : x = y :=
  zf.ext x y fun a => ⟨fun ha => absurd ha (hx a), fun ha => absurd ha (hy a)⟩

theorem succUnique {x y z : M} (h : Succ x y) (k : Succ x z) : y = z :=
  zf.ext y z fun a => (h a).trans (k a).symm

theorem inductionOn (hw : Omega w) (P : M → Prop)
    (hd : PredD (fun v : Fin 1 → M => P (v 0)))
    (hz : ∀ x, EmptySet x → P x)
    (hs : ∀ x y, x ∈ᵐ w → Succ x y → P x → P y) :
    ∀ n, n ∈ᵐ w → P n := by
  obtain ⟨s,h⟩ := zf.sep P w hd
  have hi : InductiveSet s := by
    constructor
    · obtain ⟨z,e,k⟩ := hw.1.1
      exact ⟨z,e,(h z).2 ⟨k,hz z e⟩⟩
    · intro x hx
      obtain ⟨m,p⟩ := (h x).1 hx
      obtain ⟨y,r,t⟩ := hw.1.2 x m
      exact ⟨y,r,(h y).2 ⟨t,hs x y m r p⟩⟩
  exact fun n hn => ((h n).1 (hw.2 s hi n hn)).2

theorem zmem (hw : Omega w) (ha : EmptySet a) : a ∈ᵐ w := by
  obtain ⟨x,hx,h⟩ := hw.1.1
  exact zf.emptyUnique hx ha ▸ h

theorem smem (hw : Omega w) (ha : a ∈ᵐ w) (s : Succ a b) : b ∈ᵐ w := by
  obtain ⟨x,hx,h⟩ := hw.1.2 a ha
  exact zf.succUnique hx s ▸ h

theorem natSub (hw : Omega w) (ha : a ∈ᵐ w) : Sub a w := by
  refine zf.inductionOn hw (fun n => Sub n w) ?_ ?_ ?_ a ha
  · unfold Sub
    fol
  · exact fun _ e x hx => absurd hx (e x)
  · intro x y h s p t ht
    rcases (s t).1 ht with r|r
    · exact p t r
    · exact r.symm ▸ h

theorem transitiveNat (hw : Omega w) (ha : a ∈ᵐ w) : ∀ t, t ∈ᵐ a → Sub t a := by
  refine zf.inductionOn hw (fun n => ∀ t, t ∈ᵐ n → Sub t n) ?_ ?_ ?_ a ha
  · unfold Sub
    fol
  · exact fun _ e t ht => absurd ht (e t)
  · intro x y _ s p t ht
    rcases (s t).1 ht with r|r
    · exact (p t r).trans s.sub
    · exact r.symm ▸ s.sub

theorem naturalCases (hw : Omega w) (ha : a ∈ᵐ w) :
    EmptySet a ∨ ∃ b, b ∈ᵐ w ∧ Succ b a := by
  refine zf.inductionOn hw (fun n => EmptySet n ∨ ∃ m, m ∈ᵐ w ∧ Succ m n) ?_
    (fun _ e => .inl e) (fun x _ hx s _ => .inr ⟨x,hx,s⟩) a ha
  unfold EmptySet Succ
  fol

theorem succBelow (hw : Omega w) (hc : c ∈ᵐ w) (s : Succ a b) (ha : a ∈ᵐ c) :
    b ∈ᵐ c ∨ b = c := by
  refine zf.inductionOn hw (fun n => a ∈ᵐ n → b ∈ᵐ n ∨ b = n) ?_
    (fun _ e h => absurd h (e a)) ?_ c hc ha
  · fol
  · intro x y _ t p h
    rcases (t a).1 h with r|r
    · exact .inl ((t b).2 (p r))
    · subst x
      exact .inr (zf.succUnique s t)

theorem zeroBelow (hw : Omega w) (ha : EmptySet a) (hb : b ∈ᵐ w) :
    a ∈ᵐ b ∨ a = b := by
  refine zf.inductionOn hw (fun n => a ∈ᵐ n ∨ a = n) ?_
    (fun _ e => .inr (zf.emptyUnique ha e)) (fun _ _ _ s p => .inl ((s a).2 p)) b hb
  fol

theorem trichotomy (hw : Omega w) (ha : a ∈ᵐ w) (hb : b ∈ᵐ w) :
    a ∈ᵐ b ∨ a = b ∨ b ∈ᵐ a := by
  refine zf.inductionOn hw (fun n => n ∈ᵐ b ∨ n = b ∨ b ∈ᵐ n) ?_ ?_ ?_ a ha
  · fol
  · intro x e
    exact (zf.zeroBelow hw e hb).imp_right Or.inl
  · intro x y _ s p
    rcases p with r|r|r
    · exact (zf.succBelow hw hb s r).imp_right Or.inl
    · exact .inr (.inr ((s b).2 (.inr r.symm)))
    · exact .inr (.inr (s.sub b r))

theorem asymm {x y : M} (hxy : x ∈ᵐ y) : ¬ y ∈ᵐ x := by
  intro hyx
  obtain ⟨a,p⟩ := zf.pairing x y
  obtain ⟨t,ht,hd⟩ := zf.foundation a ⟨x,p.left⟩
  rcases (p t).1 ht with rfl|rfl
  · exact hd y hyx p.right
  · exact hd x hxy p.left

theorem natLE (hw : Omega w) (ha : a ∈ᵐ w) (hb : b ∈ᵐ w) :
    Sub a b ↔ a ∈ᵐ b ∨ a = b := by
  constructor
  · intro h
    rcases zf.trichotomy hw ha hb with r|r|r
    · exact .inl r
    · exact .inr r
    · exact absurd (h b r) (zf.not_mem_self b)
  · rintro (k|rfl)
    · exact zf.transitiveNat hw hb a k
    · exact .refl _

theorem indWithin (hw : Omega w) (P : M → Prop)
    (hd : PredD (fun v : Fin 1 → M => P (v 0)))
    (hz : ∀ x, x ∈ᵐ w → EmptySet x → P x)
    (hs : ∀ x y, x ∈ᵐ w → y ∈ᵐ w → Succ x y → P x → P y) :
    ∀ n, n ∈ᵐ w → P n :=
  zf.inductionOn hw P hd (fun z h => hz z (zf.zmem hw h) h)
    (fun x y hx s => hs x y hx (zf.smem hw hx s) s)

theorem minimum (hw : Omega w) {s : M} (hs : Sub s w) (hs' : InhabitedSet s) :
    ∃ i, i ∈ᵐ s ∧ ∀ j, j ∈ᵐ s → Sub i j := by
  obtain ⟨i,hi,h⟩ := zf.foundation _ hs'
  refine ⟨i,hi,fun j hj => (zf.natLE hw (hs i hi) (hs j hj)).2 ?_⟩
  rcases zf.trichotomy hw (hs i hi) (hs j hj) with r|r|r
  · exact .inl r
  · exact .inr r
  · exact absurd hj (h j r)

end ZF
end IU844

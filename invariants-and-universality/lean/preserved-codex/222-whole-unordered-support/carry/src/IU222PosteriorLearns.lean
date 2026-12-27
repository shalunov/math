import IU222PosteriorTruth
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y : Real M → Real M} {T : N M → Real M → Prop}

def Incorrect (P : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (i a b j : N M) (r : Real M) :=
  ¬(Predicts P X Y T i a b j r ↔ T i r)

def Fails (P : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (z : N M) (r : Real M) :=
  P r ∧ 0 < lo (hi z) ∧ lo (hi z) < hi (hi z) ∧
    Often (Incorrect P X Y T (lo z) (lo (hi z)) (hi (hi z))) r

theorem failsD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) : ChoiceDef M (Fails P X Y T) := by
  intro Γ A z r u v
  let j := (Num.norm (V.last A)).up
  let k := Num.norm (V.last A.up)
  let f := predictsD p x y t u.lo.up.up u.hi.lo.up.up u.hi.hi.up.up k v.up.up
  exact (p v).and (((Num.const _).lt u.hi.lo).and ((u.hi.lo.lt u.hi.hi).and
    (D.allN (D.exN ((j.le k).and (f.iff (t u.lo.up.up v.up.up)).neg)))))

theorem fails_null (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (s : IsObserved P X Y) (t : ChoiceDef M T) (z : N M) :
    Vanishes (Fails P X Y T z) := by
  intro k
  let a := lo (hi z)
  let b := hi (hi z)
  by_cases l : 0 < a ∧ a < b
  · apply ((true_returns_null ad p x y s t (lo z) l.2 (S k)).either
        (false_returns_null ad p x y s t (lo z) b l.1 (S k))).sub
    intro r h
    by_cases e : T (lo z) r
    · refine .inl ⟨h.1,e,fun i => ?_⟩
      obtain ⟨j,v,u⟩ := h.2.2.2 i
      exact ⟨j,v,fun g => u (iff_of_true g e)⟩
    refine .inr ⟨h.1,e,fun i => ?_⟩
    obtain ⟨j,v,u⟩ := h.2.2.2 i
    exact ⟨j,v,byContradiction fun g => u (iff_of_false g e)⟩
  exact (true_returns_null ad p x y s t 0 (next 0) k).sub fun _ h =>
    (l ⟨h.2.1,h.2.2.1⟩).elim

def Learns (P : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (r : Real M) :=
  P r → ∀ i a b, 0 < a → a < b → ∃ m, ∀ j, m ≤ j →
    (Predicts P X Y T i a b j r ↔ T i r)

/-- The conditional readings converge to the actual indicators for all
internal tests in the bank. Both true and false queries use a common
exceptional set, before restriction to any digit grid. -/
theorem learns_ae (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (s : IsObserved P X Y) (t : ChoiceDef M T) :
    AE M (Learns P X Y T) := by
  have d : Region M (fun r => ∀ z, ¬Fails P X Y T z r) := by
    intro Γ A r v
    exact D.allN (failsD p x y t (Num.norm (V.last _)) v.up).neg
  have g : AE M (fun r => ∀ z, ¬Fails P X Y T z r) := by
    apply (raw_law ad d).mpr
    intro k
    apply (thin_sum ad (failsD p x y t) (k:=k) (fun z => fails_null ad p x y s t z _)).sub
    intro r h
    obtain ⟨z,e⟩ := not_forall.mp h
    exact ⟨z,not_not.mp e⟩
  apply g.imp
  intro r h u i a b v l
  apply byContradiction
  intro z
  apply h (cp i (cp a b))
  simp only [Fails,lo_cp,hi_cp]
  refine ⟨u,v,l,fun m => ?_⟩
  obtain ⟨j,f⟩ := not_forall.mp (fun g => z ⟨m,g⟩)
  exact ⟨j,byContradiction fun g => f (fun e => (g e).elim),fun g => f (fun _ => g)⟩

end IU222FO.Decode

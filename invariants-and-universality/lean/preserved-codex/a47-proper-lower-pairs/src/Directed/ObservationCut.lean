import Directed.ChangeEstimate
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
variable {E R₀ S₀ : Real M → Prop}

/-- Two closed source classes that do not share an observation are
distinguished by a finite observation prefix on a closed domain of
arbitrarily large measure. -/
def separatedAt (U V C R : Real M) (n : N M) (x y : Real M) :=
  separate U 0 C 0 1 0 n x y ∨ stage V 0 n x ∨ stage V 0 n y ∨
    stage R 0 n x ∨ stage R 1 n y

theorem separation_level (U V C R : Real M)
    (u : ∀ x y, ∃ n, separatedAt U V C R n x y) :
    ∃ n, ∀ x y, separatedAt U V C R n x y := by
  apply pair_compact (P:=separatedAt U V C R) _ _ _ u
  · intro Γ A _ _ _ n x y
    exact (separateD U 0 C 0 1 0 n x y).or
      ((stageD (RV.const V) (Num.const 0) n x).or
       ((stageD (RV.const V) (Num.const 0) n y).or
        ((stageD (RV.const R) (Num.const 0) n x).or (stageD (RV.const R) (Num.const 1) n y))))
  · intro n x y z w l t q
    exact q.imp (separate_local _ _ _ _ _ _ _ _ _ _ _ l t)
      (Or.imp (stageL _ _ _ _ _ l) (Or.imp (stageL _ _ _ _ _ t)
        (Or.imp (stageL _ _ _ _ _ l) (stageL _ _ _ _ _ t))))
  intro i j l x y q
  exact q.imp (separate_mono _ _ _ _ _ _ _ _ l _ _)
    (Or.imp (stage_mono l _) (Or.imp (stage_mono l _)
      (Or.imp (stage_mono l _) (stage_mono l _))))

def divided (F : Real M → Real M) (R₀ S₀ : Real M → Prop) :=
  ∀ x y, R₀ x → S₀ y → F x ≠ F y

theorem disjoint_level (a : divided F R₀ S₀)
    (f : ∀ x, ¬OpenAt U 0 x → ∀ i d b, bit (F x) d = b ↔ OpenAt C (cp i (cp d b)) x)
    (r : ∀ x, ¬OpenAt V 0 x → (¬R₀ x ↔ OpenAt R 0 x) ∧ (¬S₀ x ↔ OpenAt R 1 x)) :
    ∃ n, ∀ x y, ¬OpenAt U 0 x → ¬OpenAt U 0 y → ¬OpenAt V 0 x → ¬OpenAt V 0 y →
      R₀ x → S₀ y → ¬Agree (F x) (F y) n := by
  have t (x y) : ∃ n, separatedAt U V C R n x y := by
    by_cases b : OpenAt U 0 x
    · obtain ⟨n,h⟩ := (covered ..).mp b
      exact ⟨n,.inl (.inl h)⟩
    by_cases c : OpenAt U 0 y
    · obtain ⟨n,h⟩ := (covered ..).mp c
      exact ⟨n,.inl (.inr (.inl h))⟩
    by_cases q : OpenAt V 0 x
    · obtain ⟨n,h⟩ := (covered ..).mp q
      exact ⟨n,.inr (.inl h)⟩
    by_cases s : OpenAt V 0 y
    · obtain ⟨n,h⟩ := (covered ..).mp s
      exact ⟨n,.inr (.inr (.inl h))⟩
    by_cases w : R₀ x
    · by_cases z : S₀ y
      · obtain ⟨d,g⟩ := not_forall.mp (mt (Real.by_bit (r:=F x) (s:=F y)) (a x y w z))
        obtain ⟨m,o⟩ := (covered ..).mp ((f x b 0 d _).mp rfl)
        obtain ⟨n,l⟩ := (covered ..).mp ((f y c 1 d _).mp rfl)
        exact ⟨plus (S d) (plus m n),.inl (.inr (.inr (.inr
          ⟨d,tll (next _) (leP _ _),_,_,g,stage_mono (ll (leP _ _) (leQ _ _)) _ o,
            stage_mono (ll (leQ _ _) (leQ _ _)) _ l⟩)))⟩
      obtain ⟨n,h⟩ := (covered ..).mp ((r y s).2.mp z)
      exact ⟨n,.inr (.inr (.inr (.inr h)))⟩
    obtain ⟨n,h⟩ := (covered ..).mp ((r x q).1.mp w)
    exact ⟨n,.inr (.inr (.inr (.inl h)))⟩
  obtain ⟨n,p⟩ := separation_level _ _ _ _ t
  refine ⟨n,fun x y b c q s w z u => ?_⟩
  rcases p x y with (h|h|⟨_,h,_⟩|⟨d,l,e,j,h,i,o⟩)|h|h|h|h
  · exact b (stage_open _ h)
  · exact c (stage_open _ h)
  · exact nz h.symm
  · have v := (f x b 0 d e).mpr (stage_open _ i)
    have j₀ := (f y c 1 d j).mpr (stage_open _ o)
    exact h (v.symm.trans ((u _ l).trans j₀))
  · exact q (stage_open _ h)
  · exact s (stage_open _ h)
  · exact (r x q).1.mpr (stage_open _ h) w
  exact (r y s).2.mpr (stage_open _ h) z

end Predictor

end Directed

import Directed.MaskBoundary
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

theorem block_full (X : Real M) (a : m ≤ n) :
    stretch (amt universeSet X m n) m = pow n := by
  obtain ⟨l,rfl⟩ := apart a
  rw [amt,size_scale (blockR (univR M) _ _) (blockL (univL m) X (refl _))]
  change stretch (stretch (amt universeSet X m m) l) m = _
  rw [Energy.block_one,←stretch_assoc,comm l]
  rfl

theorem prefix_cut (q : Thin (onBlock (fun x => ¬OpenAt W 0 x) X m) (plus b₀ m)) :
    Cut false W b₀ X m := by
  obtain ⟨U,c,t⟩ := q
  let P := fun n z => m ≤ n ∧ (Agree X z m → stage W 0 n z ∨ stage U (plus b₀ m) n z)
  have d : ChoiceDef M P := fun n z =>
    ((Num.const m).le n).and ((agreeD (RV.const X) z (Num.const m)).imp
      ((stageD (RV.const W) (Num.const 0) n z).or
        (stageD (RV.const U) (Num.const _) n z)))
  have l (n) : Local n (P n) := by
    rintro x y h ⟨a,g⟩
    refine ⟨a,fun v => ?_⟩
    exact (g (fun i e => (v _ e).trans ((h.mono a) i e).symm)).imp
      (stageL _ _ _ _ _ h) (stageL _ _ _ _ _ h)
  have u i j (a : i ≤ j) x (v : P i x) : P j x :=
    ⟨ll v.1 a,fun e => (v.2 e).imp (stage_mono a x) (stage_mono a x)⟩
  have h (x) : ∃ n, P n x := by
    by_cases r : Agree X x m
    · by_cases s : OpenAt W 0 x
      · obtain ⟨j,a⟩ := (covered ..).mp s
        exact ⟨plus m j,leP _ _,fun _ => .inl (stage_mono (leQ _ _) _ a)⟩
      obtain ⟨j,a⟩ := (covered ..).mp (t x ⟨r,s⟩)
      exact ⟨plus m j,leP _ _,fun _ => .inr (stage_mono (leQ _ _) _ a)⟩
    exact ⟨m,refl _,fun e => (r e).elim⟩
  obtain ⟨n,y⟩ := bounded_stage d l u h
  have e : m ≤ n := (y X).1
  have o : amt (leftIn W n) X m n ≤ charge U (plus b₀ m) n :=
    size_mono (blockR (leftR W n) X m) (stageR U _ n) n
      fun x w => ((y x).2 w.1).resolve_left w.2
  have f := ll (stretch_mono _ o) ((bound_iff _ _).mp c n)
  rw [stretch_assoc,←block_full X e] at f
  exact ⟨n,zle _,e,cancel_stretch f⟩

theorem uniform_gap (ad : AD M) (d : Region M D)
    (t : ∀ x m, Thin (onBlock D x m) (plus (S b₀) m)) : Thin D b₀ := by
  apply from_closed ad d
  intro W u
  apply closed_small (F:=fun _ => universeSet) (fun _ x => univR _ x) univL
  · exact fun m a _ => prefix_cut ((t a m).sub fun x h => ⟨h.1,u x h.2⟩)
  exact fun _ _ => ⟨0,trivial⟩

end Predictor

end Directed

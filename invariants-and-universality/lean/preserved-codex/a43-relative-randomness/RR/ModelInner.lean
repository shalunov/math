import RR.ModelStopping
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Reading
variable {a r' : Real M} {U : Real M} {b t d L : N M} {P Q : Real M → Prop}

variable {mode : Bool}

def universeSet (_ : Real M) := True
theorem univR (M : Model.{u}) : Region M (universeSet (M:=M)) :=
  fun _ => (D.no _).neg.congr (fun _ => ⟨fun _ => trivial,fun _ h => h⟩)
theorem univL (m : N M) : Local m universeSet := fun _ _ _ h => h

theorem clopen_thin (p : Region M P) (q : Local n P)
    (l : stretch (size P n) b ≤ pow n) : Thin P b := by
  obtain ⟨v,h⟩ := exact_mask p n
  exact ⟨finiteOpen v,h.legal p q l,fun a u =>
    (finiteOpen_eq _ _ _).mpr ((h.bans q a).mpr u)⟩

theorem closed_thin (q : stretch (size (leftIn U n) n) b ≤ pow n) :
    Thin (fun x => ¬OpenAt U 0 x) b :=
  (clopen_thin (leftR U n) (leftL U n) q).sub (fun x h t => h (stage_open x t))

/-- Passing to closed subsets loses at most one dyadic level. -/
theorem from_closed (ad : AD M) (p : Region M P)
    (h : ∀ W, (∀ x, ¬OpenAt W 0 x → P x) → Thin (fun x => ¬OpenAt W 0 x) (S b)) :
    Thin P b := by
  obtain ⟨V,C,v,c⟩ := open_rows (P:=fun _ x => ¬P x) ad (fun _ x => (p x).neg) (S b)
  obtain ⟨W,w⟩ := solo_open (P:=fun x => OpenAt V 0 x ∨ OpenAt C 0 x)
    (fun x => (openR _ _ x).or (openR _ _ x)) ((openO _ _).either (openO _ _))
  have r (x) (g : ¬OpenAt W 0 x) : P x :=
    not_not.mp fun t => g ((w x).mpr (.inr ((c x (fun y => g ((w x).mpr (.inl y))) 0).mp t)))
  apply (v.either (h W r)).sub
  intro x t
  by_cases u : OpenAt V 0 x
  · exact .inl u
  exact .inr fun z => (c x u 0).mpr (((w x).mp z).resolve_left u) t

/-- A cylinder disjoint from a closed class has a finite stage
already disjoint from that class, with no standardness restriction. -/
theorem empty_prefix (h : ∀ x, Agree a x m → OpenAt U 0 x) :
    ∃ n, m ≤ n ∧ ∀ x, Agree a x m → stage U 0 n x := by
  let F := fun n x => m ≤ n ∧ (Agree a x m → stage U 0 n x)
  have d : ChoiceDef M F := fun n x => ((Num.const _).le n).and
    ((agreeD (RV.const _) x (Num.const _)).imp (stageD (RV.const _) (Num.const _) n x))
  have l (n) : Local n (F n) := by
    rintro x y t ⟨b,u⟩
    refine ⟨b,fun v => stageL _ _ _ _ _ t (u ?_)⟩
    exact fun i g => (v _ g).trans (t _ (tll g b)).symm
  have u (n j) (t : n ≤ j) (x) (e : F n x) : F j x :=
    ⟨ll e.1 t,fun v => stage_mono t _ (e.2 v)⟩
  have z (x) : ∃ n, F n x := by
    by_cases v : Agree a x m
    · obtain ⟨n,e⟩ := (covered _ _ _).mp (h x v)
      exact ⟨plus m n,leP _ _,fun _ => stage_mono (leQ _ _) _ e⟩
    exact ⟨m,refl _,fun e => (v e).elim⟩
  obtain ⟨n,v⟩ := bounded_stage d l u z
  exact ⟨n,(v a).1,fun x => (v x).2⟩

theorem empty_at (mode : Bool) (P : Real M → Prop) (b L : N M)
    (h : ∀ x, Agree a x m → OpenAt U 0 x) :
    At mode U P b L a m := by
  obtain ⟨n,e,v⟩ := empty_prefix h
  refine ⟨plus n L,leQ _ _,ll e (leP _ _),?_⟩
  have p : amt (leftIn U (plus n L)) a m (plus n L) = 0 :=
    zero fun x u t => t (stage_mono (leP _ _) _ (v x u))
  rw [p];exact ratio_zero _ _ _

end Reading
end RR.Internal

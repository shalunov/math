import RR.ModelOpenMass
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

variable {R C : Real M} {H : Real M → Real M} {G : Real M → Prop}

/-- The level witnessing inclusion of a closed class in the enumerated open. -/
theorem stage_inclusion (h : ∀ x, ¬OpenAt U 0 x → OpenAt C i x) (m : N M) :
    ∃ n, m ≤ n ∧ ∀ x, leftIn U n x → stage C i n x := by
  let P := fun n x => stage U 0 n x ∨ stage C i n x
  have u : ChoiceDef M P := fun n x => (stageD (RV.const _) (Num.const _) n x).or
    (stageD (RV.const _) (Num.const _) n x)
  have l (n) : Local n (P n) := fun x y t v =>
    v.imp (stageL _ _ _ _ _ t) (stageL _ _ _ _ _ t)
  have v (n k) (p : n ≤ k) (x) (q : P n x) : P k x :=
    q.imp (stage_mono p x) (stage_mono p x)
  obtain ⟨n,g⟩ := bounded_stage u l v (by
    intro x
    by_cases p : OpenAt U 0 x
    · obtain ⟨j,w⟩ := (covered _ _ _).mp p
      exact ⟨j,.inl w⟩
    obtain ⟨j,w⟩ := (covered _ _ _).mp (h x p)
    exact ⟨j,.inr w⟩)
  exact ⟨plus n m,leQ _ _,fun x y => (v _ _ (leP n m) x (g x)).resolve_left y⟩

theorem closed_exclude (h : ∀ x, ¬OpenAt U 0 x → ¬OpenAt C i x) (m : N M) :
    ∃ n, m ≤ n ∧ ∀ x, leftIn U n x → ¬stage C i m x := by
  obtain ⟨B,w⟩ := solo_open (P:=fun x => ¬stage C i m x)
    (fun v => (stageR _ _ _ v).neg) (stageL _ _ _).neg.overt
  obtain ⟨n,l,r⟩ := stage_inclusion (U:=U) (C:=B) (i:=0)
    (fun x a => (w x).mpr (fun u => h x a (stage_open _ u))) m
  exact ⟨n,l,fun x p => (w x).mp (stage_open _ (r x p))⟩

theorem open_margins (q : ∀ x, G x → ∀ i, bit (H x) i = 1 ↔ OpenAt C i x)
    (r : ∀ i m x, Trigger R i m x ↔ Above C i x m) : Margins G H R := by
  constructor
  · intro i a m W t l
    obtain ⟨n,v,p⟩ := (r _ _ _).mp t
    have s := arithmetic (partition v (stageR C i n) (stageL C i n) a) p
    obtain ⟨j,u,f⟩ := closed_exclude (U:=W) (C:=C) (i:=i)
      (fun x h o => (l x h).2 ((q x (l x h).1 i).mpr o)) n
    obtain ⟨k,rfl⟩ := apart u
    refine ⟨plus n k,zle _,ll v u,?_⟩
    change stretch _ _ ≤ _
    have bound := stretch_mono k s
    rw [stretch_swap] at bound
    have d : Region M (fun x => ¬stage C i n x) := fun v => (stageR _ _ _ v).neg
    rw [amt,amt,← size_scale (blockR d a m) (blockL (stageL _ _ _).neg a v),
      ← size_scale (blockR (univR M) a m) (blockL (univL _) a v)] at bound
    exact ll (stretch_mono _ (size_mono (blockR (leftR _ _) _ _) (blockR d _ _) _
      (fun x y => ⟨y.1,f x y.2⟩))) bound
  intro i a m W t l
  obtain ⟨n,v,h⟩ := stage_inclusion (U:=W) (C:=C) (i:=i)
    (fun x k => (q x (l x k).1 _).mp (l x k).2) m
  have u : Exit.Gain (precision i) (amt universeSet a m n) (amt (stage C i n) a m n) :=
    not_not.mp fun b => t ((r _ _ _).mpr ⟨n,v,b⟩)
  exact ⟨n,zle _,v,gap_next u (size_mono (blockR (leftR _ _) _ _)
    (blockR (stageR _ _ _) _ _) _ (fun x y => ⟨y.1,h x y.2⟩))⟩

end Reading
end RR.Internal

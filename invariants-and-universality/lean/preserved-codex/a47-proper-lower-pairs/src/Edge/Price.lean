import Edge.Cap
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {F H : Real M → Prop}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

open CohenInternal

theorem trial_children (e : N M) (P : Real M) (t : N M)
    (a : Agree B X n) (b : Agree B Y n) (g : bit X n = 0) (f : bit Y n = 1) :
    plus (size (trial e P X (S n) t) t) (size (trial e P Y (S n) t) t) ≤
      size (trial e P B n t) t := by
  have u : Region M (trial e P X (S n) t) := trialR e P X (S n) t
  have v : Region M (trial e P Y (S n) t) := trialR e P Y (S n) t
  let D Z := trial e P X (S n) t Z ∨ trial e P Y (S n) t Z
  have r : Region M D := fun z => (u z).or (v z)
  have eq : size D t = plus (size (trial e P X (S n) t) t) (size (trial e P Y (S n) t) t) := size_add u v (trialL _ _ _ _ _) (fun _ => trial_sep g f) (fun _ => Iff.rfl)
  rw [←eq]
  exact size_mono r (trialR _ _ _ _ _) _ (fun _ q => q.elim (trial_parent a) (trial_parent b))

def safe (e : N M) (P : Real M) (k t i : N M) (X : Real M) :=
  ∀ j, j < i → ¬ heavy e P k t X j

theorem safeD (e : N M) (P : Real M) (k t : N M) (b : RV A x) (i : Num A p) :
    D A (fun z => safe e P k t (p z) (x z)) := by
  apply D.allN
  let j := Num.norm (IU823FO.V.last A)
  exact (j.lt i.up).imp (heavyD _ _ _ _ b.up j).neg

theorem safe.next (h : safe e P k t n X) (r : ¬heavy e P k t X n) (a : Agree X Y n) :
    safe e P k t (S n) Y := by
  intro i l b
  have z := heavy_change (flip (a.mono (ltS.mp l))) b
  rcases ltS.mp l with rfl|w
  · exact r z
  exact h _ w z

def budget (e : N M) (P : Real M) (k t i : N M) (X : Real M) :=
  stretch (size (part (cross e P k t) X i) t) k ≤ size (trial e P X i t) t

theorem budgetD (e : N M) (P : Real M) (k t : N M) (b : RV A x) (i : Num A p) :
    D A (fun z => budget e P k t (p z) (x z)) := by
  apply (stretchD (partD (crossR _ _ _ _) b i t) (Num.const _)).le
  apply countD (P:=fun z => slice (trial e P (x z) (p z) t) t)
  apply D.exR
  let y := RV.view (IU823FO.V.last A.up)
  exact ((Num.norm (IU823FO.V.last A)).up.eq (cylD y (Num.const _))).and
    (LeastPredecessor.Internal.trialD (Num.const _) (RV.const _) b.up.up i.up.up (Num.const _) y)

theorem budget_hit (l : n ≤ t) (a : heavy e P k t X n) : budget e P k t n X :=
  ll (stretch_mono _ (size_mono (partR (crossR _ _ _ _) _ _) (boxR _ _ _) _
    fun _ h => ⟨l,h.1⟩)) (le_of_lt a)

/-- First violation, charged once to the corresponding input prefix mass. -/
theorem cross_price (e : N M) (P : Real M) (k t : N M) :
    stretch (size (cross e P k t) t) k ≤ pow t := by
  have h : safe e P k t 0 P → budget e P k t 0 P := by
    apply tree (n:=t) (L:=fun i X => safe e P k t i X → budget e P k t i X)
    · exact fun i b => (safeD _ _ _ _ b i).imp (budgetD _ _ _ _ b i)
    · intro X a
      by_cases v : heavy e P k t X t
      · exact budget_hit (refl _) v
      have r : ∀ Y, ¬part (cross e P k t) X t Y := by
        rintro Y ⟨b,j,l,g⟩
        exact a.next v b j l g
      unfold budget
      rw [size_nil r,zero_stretch]
      exact zle _
    intro i X u ih a
    by_cases v : heavy e P k t X i
    · exact budget_hit (le_of_lt u) v
    obtain ⟨Y,b,g⟩ := Exit.bit_split X i 0 (.inl rfl)
    obtain ⟨Z,c,f⟩ := Exit.bit_split X i 1 (.inr rfl)
    unfold budget
    rw [part_split (crossR _ _ _ _) ((cross_stages e P).localAt k t) u b c g f,stretch_add]
    exact ll (sum_mono (ih Y b (a.next v b)) (ih Z c (a.next v c))) (trial_children _ _ _ b c g f)
  have b := h fun i l => (lt0 i l).elim
  unfold budget at b
  rw [part_zero] at b
  exact ll b (size_le (trialR _ _ _ _ _) _)

def bounded (e : N M) (P : Real M) (k : N M) (X : Real M) :=
  ∀ n t, n ≤ t → ¬heavy e P k t X n

theorem random_bounded (e : N M) (h : MartinLof P X) : ∃ k, bounded e P k X := by
  have a : Stages P (fun i => cross e P (S i)) := by
    let b := cross_stages e P
    exact ⟨fun i => b.localAt _,fun i => b.grow _,b.check ident.left.succ ident.right.left ident.right.right⟩
  obtain ⟨j,u⟩ := a.pass (fun i t => cross_price _ _ _ _) h
  exact ⟨S j,fun n t l w => u t ⟨n,ltS.mpr l,w⟩⟩
end Edge

import MartinLR.Grid.Cuts
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 190000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Cut
open MartinLR.Hyp
variable {K : Real M} {β γ ρ ξ : N M}

/-- f lists reserved addresses after dropping the leading successor.
    Reservations outside this limit segment are ignored. -/
def Ready (K : Real M) (β : N M) (f : Fn M) (n x : N M) :=
  below K β x ∧ Lt K 0 x ∧ ∀ i, i < n → below K β (f i) → Lt K (f i) x

def Pick (K : Real M) (β : N M) (f : Fn M) (n x : N M) :=
  Ready K β f n x ∧ ∀ j, Lt K j x → ¬Ready K β f n j

theorem readyD {B I J : Γ → N M} {F : Γ → Fn M} {R : Γ → Real M}
    (k : RV A R) (b : Num A B) (f : FnV A F) (n : Num A I) (x : Num A J) :
    D A (fun z => Ready (R z) (B z) (F z) (I z) (J z)) := by
  apply D.and (belowD k b x)
  apply D.and (ltD k (Num.const _) x)
  apply D.allN
  let i := Num.norm (V.last A)
  have t := f.up.call i
  exact (i.lt n.up).imp ((belowD k.up b.up t).imp (ltD k.up t x.up))

theorem pickD {B I J : Γ → N M} {F : Γ → Fn M} {R : Γ → Real M}
    (k : RV A R) (b : Num A B) (f : FnV A F) (n : Num A I) (x : Num A J) :
    D A (fun z => Pick (R z) (B z) (F z) (I z) (J z)) := by
  apply D.and (readyD k b f n x)
  apply D.allN
  let i := Num.norm (V.last A)
  exact (ltD k.up i x.up).imp (readyD k.up b.up f.up n.up i).neg

theorem unique {P : N M → Prop} (h : Full K)
    (p : P x ∧ ∀ j, Lt K j x → ¬P j) (q : P y ∧ ∀ j, Lt K j y → ¬P j) : x = y := by
  rcases linear h x y with e|e|e
  · exact e
  · exact False.elim (q.2 _ e p.1)
  exact False.elim (p.2 _ e q.1)

theorem pick (h : Full K) (l : Limit K β) (u : Inside f) (n : N M) :
    ∃ ρ, Pick K β f n ρ ∧ ∀ x, Pick K β f n x → x = ρ := by
  obtain ⟨m,a,v⟩ := upper h l u n
  obtain ⟨j,t,r⟩ := l.2 _ a
  have d : LocalPred M (Ready K β f n) :=
    fun x => readyD (RV.const _) (Num.const _) (FnV.fixed u) (Num.const _) x
  have p : Ready K β f n j := by
    refine ⟨t,?_,?_⟩
    · rcases (or_assoc.mpr (linear h 0 m)).resolve_right (h.2.2 _) with e|e
      · exact e.symm ▸ r
      exact lt_trans h e r
    intro i b c
    rcases (or_assoc.mpr (linear h (f i) m)).resolve_right (v _ b c) with e|e
    · exact e.symm ▸ r
    exact lt_trans h e r
  obtain ⟨ρ,_,g⟩ := h.1.least d ⟨j,h.2.1 _,p⟩
  exact ⟨ρ,g,fun _ z => unique (P:=Ready K β f n) h z g⟩

/-- The unique child cut is strictly smaller than the parent. -/
theorem after (h : Full K) (l : Limit K β) (v : below K β ρ) :
    ∃ ξ, below K β ξ ∧ Last K (S ξ) ρ ∧
      ∀ x, Last K (S x) ρ → x = ξ := by
  obtain ⟨j,_,t⟩ := l.2 _ v
  obtain ⟨ξ,_,a,b⟩ := h.1.least (P:=Lt K ρ) (fun i => ltD (RV.const _) (Num.const _) i)
    ⟨_,h.2.1 _,t⟩
  refine ⟨ξ,?_,⟨before.mpr a,fun i q => b _ (before.mp q)⟩,?_⟩
  · obtain ⟨k,c,e⟩ := l.2 _ v
    rcases (or_assoc.mpr (linear h ξ k)).resolve_right (fun g => b _ g e) with g|g
    · exact g.symm ▸ c
    exact down h g c
  intro x w
  exact unique (P:=Lt K ρ) h ⟨before.mp w.1,fun _ t => w.2 _ (before.mpr t)⟩ ⟨a,b⟩

def Internal (K : Real M) (β i : N M) := ∃ j, below K β j ∧ Lt K i j

theorem inside_child (h : Full K) (v : Last K γ ρ) (w : Internal K γ i) : Lt K i ρ := by
  obtain ⟨j,a,b⟩ := w
  rcases (last_spec h v j).mp a with rfl|c
  · exact b
  exact lt_trans h b (before.mp c)

theorem inside_parent (h : Full K) (l : Limit K β) (e : below K β ξ)
    (p : Internal K (S ξ) i ∨ below K β i) : Internal K β i := by
  apply l.2
  rcases p with ⟨j,r,t⟩|s
  · exact down h t (down h (before.mp r) e)
  exact s

/-- Next reservations include ρ and the entire recorded support through
    the last leaf below β. No bound depends on standard finiteness. -/
theorem separate (p : Pick K β f n ρ) (q : Pick K β g m ξ)
    (r : ∃ i, i < m ∧ g i = ρ) (s : Fn M) (t : N M)
    (v : ∀ i, i < t → below K β (s i) → ∃ j, j < m ∧ g j = s i) :
    Lt K ρ ξ ∧ ∀ i, i < t → below K β (s i) → Lt K (s i) ξ := by
  obtain ⟨i,a,b⟩ := r
  constructor
  · rw [←b]
    exact q.1.2.2 _ a (b.symm ▸ p.1.1)
  intro j c d
  obtain ⟨k,e,w⟩ := v _ c d
  rw [←w]
  exact q.1.2.2 _ e (w.symm ▸ d)

theorem score_tower (h : Full K) (v : below K β i) (c : Coins m)
    {V : N M → Real M → N M} (u : Inside f) (w : Scalar V)
    (l : ∀ i, i < n → Window c.width (V i)) (x : Real M) :
    score c (mask K (S i)) (score c (mask K β) (weighted n f V)) x =
      m * sigma n (fun j => f j * score c (mask K (S i)) (V j) x) :=
  weighted_tower c (maskD _ _) (maskD _ _) (sub h v) u w l x
end Schedule.Cut

end MartinLR.Grid

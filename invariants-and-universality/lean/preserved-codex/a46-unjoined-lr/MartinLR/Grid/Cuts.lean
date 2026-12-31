import MartinLR.Grid.Receiver
import MartinLR.Hyp.Order
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 180000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Cut
open MartinLR.Hyp
variable {K : Real M} {β γ ρ ξ : N M}

/-- 0 denotes the entire suffix order. S i denotes the open cut below
    suffix row i. In particular θ is S 0 and address(i) is S i. -/
def below (K : Real M) (β i : N M) := β = 0 ∨ Lt K i (pred β)
def mask (K : Real M) (β k : N M) := below K β (lo k)
theorem belowD {B I : Γ → N M} {F : Γ → Real M}
    (h : RV A F) (b : Num A B) (i : Num A I) :
    D A (fun z => below (F z) (B z) (I z)) :=
  (b.eq (Num.const _)).or (ltD h i b.pred)

theorem maskD (K : Real M) (β : N M) : LocalPred M (mask K β) :=
  fun i => belowD (RV.const _) (Num.const _) i.lo

theorem before : below K (S i) j ↔ Lt K j i := by
  simp only [below,sn,pred_s,false_or]

theorem linear (h : Full K) (i j : N M) : i = j ∨ Lt K i j ∨ Lt K j i :=
  or_iff_not_imp_left.mpr (h.1.1.2.2.2 i j (h.2.1 _) (h.2.1 _))

theorem lt_trans (h : Full K) (p : Lt K i j) (q : Lt K j k) : Lt K i k :=
  h.1.1.2.2.1 _ _ _ p q

theorem ne_back (h : Full K) (p : Lt K i j) : ¬Lt K j i :=
  fun q => h.1.1.2.1 _ (lt_trans h p q)

theorem down (h : Full K) (p : Lt K i j) (q : below K β j) : below K β i :=
  q.imp_right (lt_trans h p)

theorem sub (h : Full K) (v : below K β i) (j) (p : mask K (S i) j) :
    mask K β j := down h (before.mp p) v

theorem theta (h : Full K) : mask K (S 0) = fun _ => False := by
  funext j
  exact propext (iff_false_intro (fun p => h.2.2 _ (before.mp p)))

theorem top (K : Real M) : mask K 0 = fun _ => True := by
  funext j
  exact propext (iff_true_intro (.inl rfl))

def Last (K : Real M) (β i : N M) :=
  below K β i ∧ ∀ j, below K β j → ¬Lt K i j
def Limit (K : Real M) (β : N M) :=
  below K β 0 ∧ ∀ i, below K β i → ∃ j, below K β j ∧ Lt K i j

theorem branch (h : Full K) (β : N M) :
    β = S 0 ∨ (∃ i, Last K β i) ∨ Limit K β := by
  apply or_iff_not_imp_left.mpr
  intro n
  apply or_iff_not_imp_left.mpr
  intro t
  constructor
  · rcases casesN β with rfl|⟨i,rfl⟩
    · exact .inl rfl
    apply before.mpr
    exact ((linear h 0 i).resolve_left (fun e => n (congrArg S e.symm))).resolve_right (h.2.2 _)
  intro i p
  apply Classical.byContradiction
  intro r
  exact t ⟨i,p,fun j q b => r ⟨j,q,b⟩⟩

theorem last_spec (h : Full K) (p : Last K β i) (j : N M) :
    below K β j ↔ j = i ∨ below K (S i) j := by
  constructor
  · intro q
    rcases linear h j i with e|e|e
    · exact .inl e
    · exact .inr (before.mpr e)
    exact False.elim (p.2 _ q e)
  rintro (rfl|q)
  · exact p.1
  exact down h (before.mp q) p.1

theorem last_unique (h : Full K) (p : Last K β i) (q : Last K β j) : i = j :=
  ((last_spec h p j).mp q.1).resolve_right (fun r => q.2 _ p.1 (before.mp r)) |>.symm

/-- The induction is internal to the model and applies also to the top cut. -/
theorem induction (h : Full K) {P : N M → Prop} (d : LocalPred M P)
    (step : ∀ β, (∀ i, below K β i → P (S i)) → P β) (β) : P β := by
  apply step
  intro i _
  exact h.1.ind (P:=fun i => P (S i)) (fun i => d i.s)
    (fun j _ u => step _ (fun k q => u k (before.mp q))) _ (h.2.1 _)

def Upper (K : Real M) (β : N M) (f : Fn M) (n x : N M) :=
  below K β x ∧ ∀ i, i < n → below K β (f i) → ¬Lt K x (f i)

theorem upperD {B I J : Γ → N M} {F : Γ → Fn M} (k : Real M)
    (b : Num A B) (f : FnV A F) (n : Num A I) (x : Num A J) :
    D A (fun z => Upper k (B z) (F z) (I z) (J z)) := by
  apply D.and (belowD (RV.const _) b x)
  apply D.allN
  let i := Num.norm (V.last A)
  have t := f.up.call i
  exact (i.lt n.up).imp ((belowD (RV.const _) b.up t).imp (ltD (RV.const _) x.up t).neg)

theorem upper (h : Full K) (l : Limit K β) (u : Inside f) (n : N M) :
    ∃ x, Upper K β f n x := by
  apply D.ind (r:=fun m => ∃ x, Upper K β f m x) _ _ _ n
  · apply D.exN
    exact upperD _ (Num.const _) (FnV.fixed u) (Num.norm (V.root M)).up (Num.norm (V.last _))
  · exact ⟨0,l.1,fun i hi => False.elim (lt0 i hi)⟩
  rintro j ⟨m,a,v⟩
  by_cases r : below K β (f j) ∧ Lt K m (f j)
  · refine ⟨f j,r.1,?_⟩
    intro i hi b t
    rcases ltS.mp hi with e|e
    · exact h.1.1.2.1 _ (e ▸ t)
    exact v i e b (lt_trans h r.2 t)
  refine ⟨m,a,?_⟩
  intro i hi b t
  rcases ltS.mp hi with e|e
  · exact r (e ▸ And.intro b t)
  exact v _ e b t
end Schedule.Cut

end MartinLR.Grid

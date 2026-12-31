import MartinLR.Grid.Paths
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 185000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Cut
open MartinLR.Hyp Computes
variable {K : Real M} {β γ ρ ξ : N M}

theorem lastD {B I : Γ → N M} {R : Γ → Real M}
    (k : RV A R) (b : Num A B) (i : Num A I) :
    D A (fun z => Last (R z) (B z) (I z)) := by
  apply D.and (belowD k b i)
  apply D.allN
  let j := Num.norm (V.last A)
  exact (belowD k.up b.up j).imp (ltD k.up i.up j).neg

theorem limitD {B : Γ → N M} {R : Γ → Real M} (k : RV A R) (b : Num A B) :
    D A (fun z => Limit (R z) (B z)) := by
  apply D.and (belowD k b (Num.const _))
  apply D.allN
  let j := Num.norm (V.last A)
  let i := Num.norm (V.last A.up)
  apply D.imp (belowD k.up b.up j)
  apply D.exN
  exact (belowD k.up.up b.up.up i).and (ltD k.up.up j.up i)

/-- Input cp β (cp n ledger). Output 0 at a leaf, S (cp 0 j) at
    an immediate predecessor, S (cp (S ρ) ξ) at a limit split. Both
    recursive calls then use cut S (hi (pred output)). -/
def Answer (K : Real M) (β n ledger y : N M) :=
  (β = S 0 ∧ y = 0) ∨
  (∃ j, Last K β j ∧ y = S (cp 0 j)) ∨
  (Limit K β ∧ ∃ ρ ξ, Pick K β (look ledger) n ρ ∧ below K β ξ ∧
     Last K (S ξ) ρ ∧ y = S (cp (S ρ) ξ))

theorem answerD {B I J Y : Γ → N M} {R : Γ → Real M}
    (k : RV A R) (b : Num A B) (n : Num A I) (j : Num A J) (y : Num A Y) :
    D A (fun z => Answer (R z) (B z) (I z) (J z) (Y z)) := by
  apply D.or ((b.eq (Num.const _)).and (y.eq (Num.const _)))
  let i := Num.norm (V.last A)
  let x := Num.norm (V.last A.up)
  apply D.or
  · apply D.exN
    exact (lastD k.up b.up i).and (y.up.eq ((Num.const _).cp i).s)
  apply D.and (limitD k b)
  apply D.exN
  apply D.exN
  have u : FnV A (fun z => look (J z)) := j.up.look i
  exact (pickD k.up.up b.up.up u.up.up n.up.up i.up).and ((belowD k.up.up b.up.up x).and
    ((lastD k.up.up x.s i.up).and (y.up.up.eq (i.up.s.cp x).s)))

theorem answer (h : Full K) (β n ledger : N M) : ∃ y, Answer K β n ledger y := by
  rcases branch h β with v|⟨j,p⟩|l
  · exact ⟨_,.inl ⟨v,rfl⟩⟩
  · exact ⟨_,.inr (.inl ⟨_,p,rfl⟩)⟩
  obtain ⟨ρ,g,_⟩ := pick h l (Lottery.look_in ledger) n
  obtain ⟨ξ,t,s,_⟩ := after h l g.1.1
  exact ⟨_,.inr (.inr ⟨l,_,_,g,t,s,rfl⟩)⟩

theorem no_both (p : Last K β i) (q : Limit K β) : False := by
  obtain ⟨j,b,t⟩ := q.2 _ p.1
  exact p.2 _ b t

theorem deterministic (h : Full K) (p : Answer K β n m x) (q : Answer K β n m y) :
    x = y := by
  have e : ∀ i, ¬below K (S 0) i := fun _ b => h.2.2 _ (before.mp b)
  rcases p with ⟨a,rfl⟩|⟨i,b,rfl⟩|⟨l,ρ,ξ,g,_,s,rfl⟩ <;>
    rcases q with ⟨c,rfl⟩|⟨j,t,rfl⟩|⟨v,r,w,f,_,u,rfl⟩
  · rfl
  · exact False.elim (e _ (a ▸ t.1))
  · exact False.elim (e _ (a ▸ v.1))
  · exact False.elim (e _ (c ▸ b.1))
  · rw [last_unique h b t]
  · exact False.elim (no_both b v)
  · exact False.elim (e _ (c ▸ l.1))
  · exact False.elim (no_both t l)
  have r' : ρ = r := unique (P:=Ready K β (look m) n) h g f
  subst r
  obtain ⟨j,_,_,d⟩ := after h l g.1.1
  rw [d _ s,d _ u]

def dispatch (K : Real M) (i y : N M) := Answer K (lo i) (lo (hi i)) (hi (hi i)) y

def table (K : Real M) := Hyp.pack (fun z => dispatch K (lo z) (hi z))

theorem tablePC (h : Full K) {w : Real M} (v : TLe (table K) w) :
    ∃ g : Fn M, Computes (IU823FO.bit w) g ∧
      ∀ β n m, Answer K β n m (g (cp β (cp n m))) := by
  have d : LocalPred M (fun z => dispatch K (lo z) (hi z)) :=
    fun i => answerD (RV.const _) i.lo.lo i.lo.hi.lo i.lo.hi.hi i.hi
  have u : Computes (IU823FO.bit w) (IU823FO.bit (table K)) := v
  have c : Check (IU823FO.bit w) (fun i => dispatch K (lo i) (hi i)) := by
    have e : (fun i => dispatch K (lo i) (hi i)) =
        (fun i => IU823FO.bit (table K) i = 1) :=
      funext fun i => propext (pack_iff (P:=fun z => dispatch K (lo z) (hi z)) d i).symm
    rw [e]
    exact Check.eq u (kon _)
  obtain ⟨g,f,e⟩ := choose_check (P:=dispatch K) c (fun _ => answer h _ _ _)
  refine ⟨g,f,fun β n m => ?_⟩
  have p := e (cp β (cp n m))
  simp only [dispatch,lo_cp,hi_cp] at p
  exact p

theorem smaller (v : Answer K β n m x) (e : x ≠ 0) :
    below K β (hi (pred x)) := by
  rcases v with ⟨_,rfl⟩|⟨j,t,rfl⟩|⟨_,ρ,ξ,_,t,_,rfl⟩
  · exact False.elim (e rfl)
  · rw [pred_s,hi_cp];exact t.1
  rw [pred_s,hi_cp];exact t
end Schedule.Cut

end MartinLR.Grid

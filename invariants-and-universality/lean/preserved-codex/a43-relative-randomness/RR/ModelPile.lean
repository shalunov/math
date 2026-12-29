import RR.ModelShared
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery

variable {R : N M → N M → Prop}

def pile (n : N M) (R : N M → N M → Prop) (z : N M) :=
  ∃ i y, i < n ∧ R i y ∧ z = cp i y

theorem pileD (d : SeqDef M R) : SeqDef M (fun n => pile n R) := by
  intro Γ A I J u v
  apply D.exN
  apply D.exN
  let i := (Num.norm (V.last A)).up
  let y := Num.norm (V.last A.up)
  exact (i.lt u.up.up).and ((d i y).and (v.up.up.eq (i.cp y)))

theorem pile_iff (i y n : N M) :
    pile n R (cp i y) ↔ i < n ∧ R i y := by
  constructor
  · rintro ⟨j,z,h,t,e⟩
    obtain ⟨rfl,rfl⟩ := cp_inj e
    exact ⟨h,t⟩
  exact fun l => ⟨_,_,l.1,l.2,rfl⟩

theorem pile_card (d : SeqDef M R) (a : Inside f)
    (h : ∀ i, i < n → Card (R i) (f i)) :
    Card (pile n R) (sigma n f) := by
  apply D.ind (r:=fun k => k ≤ n → Card (pile k R) (sigma k f)) _ _ _ n (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const _)).imp (cardD (P:=fun t => pile (asN M t) R)
      (pileD d j.up (Num.norm (V.last _))) (sigmaD j (FnV.fixed a)))
  · intro _
    rw [sigma0 a]
    exact Card.zero fun _ ⟨_,_,l,_⟩ => lt0 _ l
  intro k ih g
  rw [sigmaS a]
  have u := (h k (Sle.mp g)).map (f:=cp k)
    (graph_exists ((Num.const k).cp (Num.norm (V.root M))))
    (fun _ _ _ _ e => (cp_inj e).2)
    (Q:=fun z => ∃ y, R k y ∧ cp k y = z) (fun _ => Iff.rfl)
  apply (ih (le_of_lt (Sle.mp g))).add u
  · rintro _ ⟨i,y,l,_,rfl⟩ ⟨z,_,e⟩
    exact ne_of_lt l (cp_inj e).1.symm
  intro z
  constructor
  · rintro ⟨i,y,l,t,rfl⟩
    rcases ltS.mp l with rfl|l
    · exact Or.inr ⟨_,t,rfl⟩
    exact Or.inl ⟨_,_,l,t,rfl⟩
  rintro (⟨i,y,l,t,rfl⟩|⟨y,t,rfl⟩)
  · exact ⟨_,_,trans l (next _),t,rfl⟩
  exact ⟨_,_,next _,t,rfl⟩

theorem copies_card {Z : N M → Prop} (d : LocalPred M Z) (c : Card Z m)
    (n : N M) : Card (pile n (fun _ => Z)) (times n m) :=
  pile_card (fun _ y => d y) (inside_const _) (fun _ _ => c)

def area (n m : N M) (R : N M → N M → Prop) :=
  sigma n (fun i => tally (R i) m)

theorem areaD {F : Γ → N M → N M → Prop} {v l : Γ → N M}
    (a : Num A v) (b : Num A l)
    (d : D A.up.up (fun z => F z.1.1 (asN M z.1.2) (asN M z.2))) :
    Num A (fun t => area (v t) (l t) (F t)) :=
  sigmaD (F:=fun t i => tally (F t i) (l t)) a
    (tallyD (A:=A.up) (P:=fun z => F z.1 (asN M z.2)) d b.up)

theorem area_card (d : SeqDef M R) (n m : N M) :
    Card (pile n (fun i j => R i j ∧ j < m)) (area n m R) := by
  have v : Inside (fun i => tally (R i) m) :=
    graph_exists (tallyD (P:=fun z => R (asN M z))
      (d (Num.norm (V.root M)).up (Num.norm (V.last _))) (Num.const _))
  exact pile_card (fun i j => (d i j).and (j.lt (Num.const m))) v
    (fun i _ => tally_card (SeqDef.row d i) m)

end Lottery

end Listing
end RR.Internal

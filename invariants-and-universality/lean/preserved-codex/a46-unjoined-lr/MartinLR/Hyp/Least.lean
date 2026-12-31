import MartinLR.Hyp.Compact
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

namespace Marks
variable {o : Real M} {P : Real M → Prop} {O : Γ → Real M}

def ClosedSet (P : Real M → Prop) :=
  ∀ x, ¬P x → ∃ n, ∀ y, Agree x y n → ¬P y

def Win (o : Real M) (P : Real M → Prop) (x : Real M) (i : N M) :=
  ∀ y, P y → (∀ j, Lt o j i → bit x j = bit y j) → bit x i = 1 → bit y i = 1

def Through (o : Real M) (P : Real M → Prop) (i : N M) (x : Real M) :=
  P x ∧ ∀ j, j = i ∨ Lt o j i → Win o P x j

def Minimum (o : Real M) (P : Real M → Prop) (x : Real M) :=
  P x ∧ ∀ i, Win o P x i

theorem winD (p : Region M P) (o : RV A O) (a : RV A X) (i : Num A I) :
    D A (fun z => Win (O z) P (X z) (I z)) := by
  apply D.allR
  let y := RV.view (V.last A)
  apply D.imp (p y)
  apply D.imp
  · apply D.allN
    let j := Num.norm (V.last A.up)
    exact (ltD o.up.up j i.up.up).imp ((bitD a.up.up j).eq (bitD y.up j))
  exact ((bitD a.up i.up).eq (Num.const _)).imp ((bitD y i.up).eq (Num.const _))

theorem throughD (p : Region M P) (o : RV A O) (i : Num A I) (a : RV A X) :
    D A (fun z => Through (O z) P (I z) (X z)) := by
  apply D.and (p a)
  apply D.allN
  let j := Num.norm (V.last A)
  exact ((j.eq i.up).or (ltD o.up j i.up)).imp (winD (P:=P) p o.up a.up j)

theorem restrict (h : Well o) (a : Through o P i x) (l : Lt o j i) :
    Through o P j x := by
  refine ⟨a.1,fun k t => a.2 _ (.inr ?_)⟩
  rcases t with rfl|t
  · exact l
  exact h.1.2.2.1 _ _ _ t l

theorem agree_through (h : Full o) (a : Through o P i x) (b : Through o P i y) :
    bit x i = bit y i := by
  let Q := fun j => (j = i ∨ Lt o j i) → bit x j = bit y j
  have d : LocalPred M Q := fun j => ((j.eq (Num.const i)).or
    (ltD (RV.const _) j (Num.const _))).imp ((bitD (RV.const _) j).eq (bitD (RV.const _) j))
  refine h.1.ind (P:=Q) d ?_ i (h.2.1 i) (.inl rfl)
  intro j _ ih t
  have e : ∀ k, Lt o k j → bit x k = bit y k := by
    intro k u
    apply ih k u
    rcases t with rfl|t
    · exact .inr u
    exact .inr (h.1.1.2.2.1 _ _ _ u t)
  exact same_bit ⟨a.2 j t _ b.1 e,b.2 j t _ a.1 (fun k u => (e k u).symm)⟩

theorem finite_chain (h : Full o) (p : Region M P) (ne : ∃ x, P x)
    {B : N M → Prop} (d : LocalPred M B)
    (e : ∀ i, B i → ∃ x, Through o P i x) (n : N M) :
    ∃ x, P x ∧ ∀ i, i < n → B i → Through o P i x := by
  apply D.ind (r:=fun n => ∃ x, P x ∧ ∀ i, i < n → B i → Through o P i x) _ _ _ n
  · apply D.exR
    let x := RV.view (V.last (base M))
    apply D.and (p x)
    apply D.allN
    let i := Num.norm (V.last (base M).up)
    exact (i.lt (Num.norm (V.root M)).up.up).imp
      ((d i).imp (throughD (P:=P) p (RV.const _) i x.up))
  · obtain ⟨x,q⟩ := ne
    exact ⟨x,q,fun i l => (lt0 _ l).elim⟩
  rintro n ⟨x,q,v⟩
  by_cases a : B n
  · by_cases t : ∃ i, i < n ∧ B i ∧ Lt o n i
    · obtain ⟨i,l,u,b⟩ := t
      refine ⟨x,q,fun j m g => ?_⟩
      rcases ltS.mp m with rfl|r
      · exact restrict h.1 (v _ l u) b
      exact v _ r g
    obtain ⟨y,b⟩ := e n a
    refine ⟨y,b.1,fun j m g => ?_⟩
    rcases ltS.mp m with rfl|r
    · exact b
    exact restrict h.1 b ((h.1.1.2.2.2 _ _ (h.2.1 j) (h.2.1 n) (ne_of_lt r)).resolve_right
      fun z => t ⟨j,r,g,z⟩)
  refine ⟨x,q,fun j m g => ?_⟩
  rcases ltS.mp m with rfl|r
  · exact (a g).elim
  exact v _ r g

theorem chain_limit (h : Full o) (p : Region M P) (c : ClosedSet P) (ne : ∃ x, P x)
    {B : N M → Prop} (d : LocalPred M B) (down : ∀ i j, B i → Lt o j i → B j)
    (e : ∀ i, B i → ∃ x, Through o P i x) :
    ∃ x, P x ∧ ∀ i, B i → Win o P x i := by
  let Q := fun x n => P x ∧ ∀ i, i < n → B i → ∀ y, Through o P i y → bit x i = bit y i
  have v : SliceD M Q := by
    intro Γ A X I x n
    apply D.and (p x)
    apply D.allN
    let i := Num.norm (V.last A)
    apply D.imp (i.lt n.up)
    apply D.imp (d i)
    apply D.allR
    let y := RV.view (V.last A.up)
    exact (throughD (P:=P) p (RV.const _) i.up y).imp
      ((bitD x.up.up i.up).eq (bitD y i.up))
  have cl (x n) (u : ¬Q x n) : ∃ k, ∀ y, Agree x y k → ¬Q y n := by
    by_cases a : P x
    · exact ⟨n,fun y g t => u ⟨a,fun i l b z m => (g i l).trans (t.2 i l b z m)⟩⟩
    obtain ⟨k,b⟩ := c x a
    exact ⟨k,fun y g t => b y g t.1⟩
  have live (n) : ∃ x, Q x n := by
    obtain ⟨x,a,b⟩ := finite_chain (P:=P) (B:=B) h p ne d e n
    exact ⟨x,a,fun i l g _ t => agree_through h (b i l g) t⟩
  obtain ⟨x,q⟩ := compact (Q:=Q) v
    (fun _ _ _ l z => ⟨z.1,fun _ t => z.2 _ (tll t l)⟩) cl live
  have eq (i) := (q (S i)).2 i (next _)
  refine ⟨x,(q 0).1,fun i b y a t l => ?_⟩
  obtain ⟨z,u⟩ := e i b
  exact u.2 i (.inl rfl) y a (fun j g =>
    (eq j (down i j b g) _ (restrict h.1 u g)).symm.trans (t j g))
    ((eq i b z u).symm.trans l)

/-- Existence at arbitrary internal countable order type, including limits. -/
theorem minimum (h : Full o) (p : Region M P) (c : ClosedSet P) (ne : ∃ x, P x) :
    ∃ x, Minimum o P x := by
  have t : ∀ i, Dom o i → ∃ x, Through o P i x := by
    apply h.1.ind (P:=fun i => ∃ x, Through o P i x)
    · intro Γ A I i
      apply D.exR
      exact throughD (P:=P) p (RV.const _) i.up (RV.view (V.last A))
    intro i _ ih
    obtain ⟨x,q,v⟩ := chain_limit (P:=P) (B:=fun j => Lt o j i) h p c ne
      (fun j => ltD (RV.const _) j (Num.const _))
      (fun _ _ a b => h.1.1.2.2.1 _ _ _ b a) ih
    by_cases a : Win o P x i
    · refine ⟨x,q,fun j l => ?_⟩
      rcases l with rfl|l
      · exact a
      exact v j l
    obtain ⟨y,g⟩ := not_forall.mp a
    have u : P y := Classical.byContradiction fun b => g (fun z => (b z).elim)
    have e : ∀ j, Lt o j i → bit x j = bit y j :=
      Classical.byContradiction fun b => g (fun _ z => (b z).elim)
    have l : bit y i ≠ 1 := fun l => g (fun _ _ _ => l)
    refine ⟨y,u,fun j m => ?_⟩
    rcases m with rfl|m
    · exact fun _ _ _ r => (l r).elim
    exact fun z b f r => v j m z b
      (fun k w => (e _ (h.1.1.2.2.1 _ _ _ w m)).trans (f _ w)) ((e _ m).trans r)
  exact chain_limit (P:=P) (B:=Dom o) h p c ne (fun i => domD (RV.const _) i)
    (fun _ _ _ _ => h.2.1 _) t |>.imp (fun _ v => ⟨v.1,fun i => v.2 i (h.2.1 _)⟩)
end Marks
end MartinLR.Hyp

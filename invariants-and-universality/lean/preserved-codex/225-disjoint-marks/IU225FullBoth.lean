import IU225Capital

open IU16410 IU823FO Classical
noncomputable section
namespace IU225.FullBoth
open IU225 IU225.Avoid
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 5500

/-- Raise the denominator without changing a masked finite-cover
    inequality or the set of active indices. -/
theorem budget_raise {a l : M.obj} {b k n : N M} (kb : k ≤ b)
    (wide : ∀ i, i < n → val M l i ≤ b) (pay₀ : cost a l b n ≤ powTwo (cut b k))
    (e : N M) : cost a l (plus b e) n ≤ powTwo (cut (plus b e) k) := by
  apply D.ind (r := fun e => cost a l (plus b e) n ≤ powTwo (cut (plus b e) k))
    _ _ _ e
  · unfold cost powTwo Has; fx
  · rwa [p0]
  · intro j ih
    rw [ps,scale _ _ (fun i hi => ll (wide i hi) (leP _ _)),
      liftCut (ll kb (leP b j)),powerS]
    exact tmon ih

theorem cost_le {a l : M.obj} {b m n : N M} (e : m ≤ n) :
    cost a l b m ≤ cost a l b n := by
  apply D.ind (r := fun n => m ≤ n → cost a l b m ≤ cost a l b n) _ _ _ n e
  · unfold cost powTwo Has; fx
  · intro h
    rw [anti h (zle _)]
    exact IU823FO.refl _
  · intro j ih h
    rcases h with rfl|h
    · exact IU823FO.refl _
    refine ll (ih (ltS.mp h)) ?_
    rw [costS]
    split
    · exact leP _ _
    · exact IU823FO.refl _

def chooseMask (a b : M.obj) (i : N M) :=
  if hi (div2 i) = 0 then Has a (lo (div2 i)) else Has b (lo (div2 i))
def chooseLen (l m : M.obj) (i : N M) :=
  if hi (div2 i) = 0 then val M l (lo (div2 i)) else val M m (lo (div2 i))
def chooseBit (u v : M.obj) (j : N M) :=
  if hi (div2 (lo j)) = 0 then Has u (cp (lo (div2 (lo j))) (hi j))
    else Has v (cp (lo (div2 (lo j))) (hi j))

theorem chooseMask_even (a b : M.obj) (i : N M) :
    chooseMask a b (ev i) ↔ Has a i := by
  simp only [chooseMask,div_even,lo_cp,hi_cp,ite_true]
theorem chooseMask_odd (a b : M.obj) (i : N M) :
    chooseMask a b (S (ev i)) ↔ Has b i := by
  simp only [chooseMask,div_odd,lo_cp,hi_cp,ite_eq_right nz]
theorem chooseLen_even (l m : M.obj) (i : N M) :
    chooseLen l m (ev i) = val M l i := by
  simp only [chooseLen,div_even,lo_cp,hi_cp,ite_true]
theorem chooseLen_odd (l m : M.obj) (i : N M) :
    chooseLen l m (S (ev i)) = val M m i := by
  simp only [chooseLen,div_odd,lo_cp,hi_cp,ite_eq_right nz]
theorem chooseBit_even (u v : M.obj) (i j : N M) :
    chooseBit u v (cp (ev i) j) ↔ Has u (cp i j) := by
  simp only [chooseBit,lo_cp,hi_cp,div_even,ite_true]
theorem chooseBit_odd (u v : M.obj) (i j : N M) :
    chooseBit u v (cp (S (ev i)) j) ↔ Has v (cp i j) := by
  simp only [chooseBit,lo_cp,hi_cp,div_odd,ite_eq_right nz]

theorem half_lt {j n : N M} (hj : j < ev n) : lo (div2 j) < n := by
  obtain ⟨i,rfl|rfl⟩ := parity j
  · rw [div_even,lo_cp]
    rcases total i n with t|t
    · exact t.resolve_left (fun e => ir _ (e ▸ hj))
    · exact (nlt (monot (.inr t) (.inr t)) hj).elim
  · rw [div_odd,lo_cp]
    rcases total i n with t|t
    · exact t.resolve_left (fun e => ir _ (e ▸ llt (.inr (IU823FO.next _)) hj))
    · exact (nlt (ll (monot (.inr t) (.inr t)) (.inr (IU823FO.next _))) hj).elim

theorem chosen_even_cost {a b l m A L : M.obj} (den n : N M)
    (mask : ∀ i, Has A i ↔ chooseMask a b i) (lens : val M L = chooseLen l m) :
    cost A L den (ev n) = plus (cost a l den n) (cost b m den n) := by
  apply D.ind (r := fun n => cost A L den (ev n) =
    plus (cost a l den n) (cost b m den n)) _ _ _ n
  · unfold cost powTwo Has ev; fx
  · rw [ev0,costZ,costZ,costZ,p0]
  · intro i ih
    rw [evS,costS,costS,ih,mask,mask,chooseMask_even,chooseMask_odd,
      lens,chooseLen_even,chooseLen_odd,costS,costS]
    split <;> split
    · exact (IU863.assoc _ _ _).trans (tw_add _ _ _ _)
    · exact IU863.assoc _ _ _
    · rw [IU863.assoc,comm (cost b m den i),← IU863.assoc]
    · rfl

private theorem dIf {Γ : Type u} {C : Ctx M Γ} {p q r : Γ → Prop}
    (h : D C p) (i : D C q) (j : D C r) : D C (fun x => if p x then q x else r x) :=
  ((h.and i).or (h.neg.and j)).congr fun x => by
    by_cases a : p x <;> simp [a]

/-- Simultaneity in the original masked dyadic-cover Full, not in a
    substituted completion or ambient space. -/
theorem full_both {P Q : Real M → Prop} (p : Full P) (q : Full Q) :
    Full (fun r => P r ∧ Q r) := by
  intro k
  obtain ⟨a,l,u,hp,cp₀⟩ := p (S k)
  obtain ⟨b,m,v,hq,cq₀⟩ := q (S k)
  let A := collect M (chooseMask a b)
  let B := collect M (chooseBit u v)
  have mask (i : N M) : Has A i ↔ chooseMask a b i :=
    collect_spec (P := chooseMask a b) (by unfold chooseMask Has div2 toggle; apply dIf <;> fx) i
  have bits (i : N M) : Has B i ↔ chooseBit u v i :=
    collect_spec (P := chooseBit u v) (by unfold chooseBit Has div2 toggle; apply dIf <;> fx) i
  obtain ⟨L,lens⟩ := code (M:=M) (f:=chooseLen l m) (by unfold chooseLen div2 toggle; fx)
  refine ⟨A,L,B,?_,?_⟩
  · intro w
    obtain ⟨n,e⟩ := parity w
    have wid : ∃ N : N M, w ≤ ev N := by
      rcases e with h|h
      · exact ⟨n,.inl h⟩
      · exact ⟨S n,.inr (by rw [h,evS]; exact IU823FO.next _)⟩
    obtain ⟨N,wn⟩ := wid
    obtain ⟨c,kc,lc,hc⟩ := hp N
    obtain ⟨d,kd,md,hd⟩ := hq N
    let D := plus c d
    have leC : c ≤ D := leP _ _
    have leD : d ≤ D := leQ _ _
    have pos : k < D := Sle.mp (ll kc leC)
    have pc := budget_raise kc lc hc d
    have pd := budget_raise kd md hd c
    rw [comm d c] at pd
    refine ⟨D,le_of_lt pos,fun i hi => ?_,?_⟩
    · have j := half_lt (tll hi wn)
      rw [lens]
      unfold chooseLen
      split
      · exact ll (lc _ j) leC
      · exact ll (md _ j) leD
    · apply ll (cost_le wn)
      rw [chosen_even_cost D N mask lens,← pay pos]
      exact monot pc pd
  · intro r bad
    have alt : ¬P r ∨ ¬Q r := by
      by_cases h : P r
      · exact .inr fun u => bad ⟨h,u⟩
      · exact .inl h
    rcases alt with bad|bad
    · obtain ⟨i,hi,z⟩ := cp₀ r bad
      refine ⟨ev i,(mask _).mpr ((chooseMask_even _ _ _).mpr hi),fun j hj => ?_⟩
      rw [lens,chooseLen_even] at hj
      rw [bits,chooseBit_even]
      exact z _ hj
    · obtain ⟨i,hi,z⟩ := cq₀ r bad
      refine ⟨S (ev i),(mask _).mpr ((chooseMask_odd _ _ _).mpr hi),fun j hj => ?_⟩
      rw [lens,chooseLen_odd] at hj
      rw [bits,chooseBit_odd]
      exact z _ hj

end IU225.FullBoth

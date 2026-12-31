import MartinLR.Weighted.Enumerated
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}

variable {P : N M → Prop} {F : Table M}
def Family (F : Table M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}, Num A i → Num A j →
    Num A (fun z => F (i z) (j z))

theorem Family.col (d : Family F) (t : N M) : Inside (fun i => F i t) :=
  graph_exists (d (Num.norm (V.root M)) (Num.const _))
theorem Family.sums (d : Family F) (n : N M) : Inside (fun j => sigma n (fun i => F i j)) :=
  graph_exists (sigmaD (F:=fun z i => F i (asN M z)) (Num.const _)
    (d (Num.norm (V.last _)) (Num.norm (V.root M)).up))
theorem Family.totals (d : Family F) : Family (fun i => collect (F i)) :=
  by intro Γ A i j u v; exact collectD (F:=fun z => F (i z)) v (d u.up (Num.norm (V.last _)))

theorem sum_collect (d : Family F) (n s : N M) :
    sigma n (fun i => collect (F i) s) = collect (fun j => sigma n (fun i => F i j)) s := by
  let f := fun j => sigma n (fun i => F i j)
  have a : Inside f := d.sums _
  have e (i : N M) : Inside (F i) :=
    graph_exists (d (Num.const _) (Num.norm (V.root M)))
  apply D.ind (r:=fun t => sigma n (fun i => collect (F i) t) = collect f t) _ _ _ s
  · let t := Num.norm (V.root M)
    exact (sigmaD (F:=fun z i => collect (F i) (asN M z)) (Num.const _)
      (d.totals (Num.norm (V.last _)) t.up)).eq (collectD t (FnV.fixed a))
  · simp only [collect0 (e _),collect0 a]
    exact times_zero _
  intro t h
  have b : Inside (fun i => collect (F i) t) := Family.col (Family.totals d) t
  simp only [collectS (e _),collectS a,ev]
  rw [sigma_add (inside_add b b) (d.col t),sigma_add b b,h]

def levelOf (i : N M) := lo (hi i)
def Tickets (P : N M → Prop) (i l : N M) : N M :=
  if P i ∧ levelOf i = l then 1 else 0
def ticket (P : N M → Prop) (t i : N M) := collect (Tickets P i) t
def flat (P : N M → Prop) (k t : N M) := sigma k (ticket P t)
def flatCount (P : N M → Prop) (k l : N M) :=
  tally (fun i => P i ∧ levelOf i = l) k

theorem ticketsD (d : LocalPred M P) : Family (Tickets P) :=
  fun i j => Num.cond ((d i).and (i.hi.lo.eq j)) (Num.const _) (Num.const _)
theorem flatCount_eq (P : N M → Prop) (k l : N M) :
    sigma k (fun i => Tickets P i l) = flatCount P k l := by
  rw [flatCount,←tally_eq]
  apply congrArg (sigma k)
  funext i
  unfold Tickets
  by_cases e : P i ∧ levelOf i = l <;> simp only [e,ite_false]
theorem flatInside (d : LocalPred M P) (k : N M) : Inside (flatCount P k) := by
  have e : (fun j => sigma k (fun i => Tickets P i j)) = flatCount P k :=
    funext (flatCount_eq P k)
  rw [←e]
  exact Family.sums (ticketsD d) k
theorem flat_eq (d : LocalPred M P) (k t : N M) :
    flat P k t = collect (flatCount P k) t := by
  unfold flat ticket
  rw [sum_collect (F:=Tickets P) (ticketsD d)]
  exact congrArg (fun g => collect g t) (funext (flatCount_eq P k))

def tallyWord (P : N M → Prop) (n l : N M) :=
  sigma (S (lastWord n)) (fun w => units P (cp n w) l)
def grouped (P : N M → Prop) (h l : N M) :=
  sigma h (fun n => tallyWord P n l)

theorem wordsD (d : LocalPred M P) : Family (tallyWord P) := by
  intro Γ A i j u v
  exact sigmaD (F:=fun z w => units P (cp (i z) w) (j z)) (lastD u).s
    (unitsD d (u.up.cp (Num.norm (V.last _))) v.up)
theorem grouped_eq (d : LocalPred M P) (h t : N M) :
    sigma h (fun n => row (allocation P) n t) = collect (grouped P h) t := by
  rw [show grouped P h = (fun j => sigma h (fun i => tallyWord P i j)) from rfl,
    ←sum_collect (wordsD d)]
  apply congrArg (sigma h)
  funext n
  exact sum_collect (F:=fun w => units P (cp n w))
    (fun i j => unitsD d ((Num.const _).cp i) j) _ _

def bundled (P : N M → Prop) (h l : N M) :=
  pile h (fun n => pile (S (lastWord n))
    (fun w j => P (tag n w l j) ∧ j < pow (S l)))

theorem bundled_card (d : LocalPred M P) (h l : N M) :
    Card (bundled P h l) (grouped P h l) := by
  refine pile_card ?_ (Family.col (wordsD d) l) (fun n _ => ?_)
  · intro Γ A i j u v
    apply D.exN; apply D.exN
    let w := (Num.norm (V.last A)).up
    let a := Num.norm (V.last A.up)
    exact (w.lt (lastD u.up.up).s).and (((d ((u.up.up.cp w).cp ((Num.const l).cp a))).and
      (a.lt (Num.const _))).and (v.up.up.eq (w.cp a)))
  exact area_card (R:=fun w j => P (tag n w l j))
    (fun w j => d (((Num.const n).cp w).cp ((Num.const l).cp j))) _ _

theorem flat_card (d : LocalPred M P) (k l : N M) :
    Card (fun i => (P i ∧ levelOf i = l) ∧ i < k) (flatCount P k l) :=
  tally_card (fun i => (d i).and (i.hi.lo.eq (Num.const _))) _

def Canonical (i : N M) :=
  tag (lo (lo i)) (hi (lo i)) (lo (hi i)) (hi (hi i)) = i
def Actual (L : Table M) (D : Real M) (i : N M) := Canonical i ∧ TrueTag L D i

variable {L : Table M} {D : Real M}

theorem actual_test (u : Semimeasure X L) (r : TLe D X) : Check (bit X) (Actual L D) :=
  (Check.eq ((ident.left.left.pair ident.left.right).pair
    (ident.right.left.pair ident.right.right)) ident).both (u.check r)

theorem actual_count (u : Semimeasure X L) (r : TLe D X) (k l : N M) :
    flatCount (Actual L D) k l ≤ grouped (TrueTag L D) k l := by
  let f := fun i : N M => cp (lo (lo i)) (cp (hi (lo i)) (hi (hi i)))
  let g := fun z : N M => tag (lo z) (lo (hi z)) l (hi (hi z))
  have a : Inside f := by
    let i := Num.norm (V.root M)
    exact graph_exists (i.lo.lo.cp (i.lo.hi.cp i.hi.hi))
  have inv (i : N M) (h : Actual L D i) (e : levelOf i = l) : g (f i) = i := by
    simp only [g,f,lo_cp,hi_cp,←e]
    exact h.1
  apply (flat_card (actual_test u r).localPred k l).le (bundled_card (u.check r).localPred _ _) a
  · rintro i ⟨⟨b,e⟩,v⟩
    have z := inv i b e
    simp only [g,f,lo_cp,hi_cp] at z
    have t := (tag_iff L D (lo (lo i)) (hi (lo i)) l (hi (hi i))).mp (z.symm ▸ b.2)
    have p : lo (lo i) < k := llt (ll (cpL _ _) (cpL _ _)) (z.symm ▸ v : tag (lo (lo i)) (hi (lo i)) l (hi (hi i)) < k)
    refine ⟨_,_,p,⟨_,_,?_,⟨?_,tll t.2 (u.units _ _)⟩,rfl⟩,rfl⟩
    · exact ltS.mpr (level_le _ _ ⟨_,t.1⟩)
    rw [z]; exact b.2
  rintro i j ⟨⟨b,e⟩,_⟩ ⟨⟨c,q⟩,_⟩ h
  exact (inv i b e).symm.trans ((congrArg g h).trans (inv j c q))

theorem actual_flat (u : Semimeasure X L) (r : TLe D X) (k t : N M) :
    flat (Actual L D) k t ≤ pow t := by
  have e := true_budget u r k t
  rw [grouped_eq (u.check r).localPred] at e
  rw [flat_eq (actual_test u r).localPred]
  exact ll (collect_mono (flatInside (actual_test u r).localPred _)
    (Family.sums (wordsD (u.check r).localPred) _) (fun l _ => actual_count u r _ l)) e


theorem grouped_le (d : LocalPred M P) (h t : N M) :
    ∃ k, ∀ l, l < t → grouped P h l ≤ flatCount P k l := by
  have a : Inside (lastWord (M:=M)) := (lastWordPC (ident (o:=bit (view M M.empty)))).1
  obtain ⟨m,u⟩ := finite_bound a h
  obtain ⟨p,r⟩ := finite_bound (f:=fun l => pow (S l))
    (graph_exists (powD (Num.norm (V.root M)).s)) t
  refine ⟨S (tag h m t p),?_⟩
  intro l y
  let f := fun i : N M => tag (lo i) (lo (hi i)) l (hi (hi i))
  let i := Num.norm (V.root M)
  have e : Inside f := graph_exists ((i.lo.cp i.hi.lo).cp ((Num.const _).cp i.hi.hi))
  have z (n w j : N M) : f (cp n (cp w j)) = tag n w l j := by simp only [f,lo_cp,hi_cp]
  apply (bundled_card d _ _).le (flat_card d _ _) e
  · rintro _ ⟨n,_,q,⟨w,j,b,⟨g,c⟩,rfl⟩,rfl⟩
    rw [z]
    exact ⟨⟨g,by simp only [levelOf,tag,hi_cp,lo_cp]⟩,ltS.mpr
      (cpMono (cpMono (le_of_lt q) (ll (ltS.mp b) (u n q)))
        (cpMono (le_of_lt y) (ll (le_of_lt c) (r l y))))⟩
  rintro _ _ ⟨n,_,_,⟨w,j,_,_,rfl⟩,rfl⟩ ⟨n',_,_,⟨w',j',_,_,rfl⟩,rfl⟩ b
  rw [z,z] at b
  obtain ⟨d,c⟩ := cp_inj b
  obtain ⟨rfl,rfl⟩ := cp_inj d
  rw [(cp_inj c).2]

theorem flat_to_mass {C : N M} (d : LocalPred M P)
    (b : ∀ k t, flat P k t ≤ stretch C t) : BoundedMass (allocation P) C := by
  intro h t
  obtain ⟨k,r⟩ := grouped_le d h t
  have e := b k t
  rw [flat_eq d] at e
  rw [grouped_eq d]
  exact ll (collect_mono (Family.sums (wordsD d) _) (flatInside d _) r) e

end MartinLR.Weighted

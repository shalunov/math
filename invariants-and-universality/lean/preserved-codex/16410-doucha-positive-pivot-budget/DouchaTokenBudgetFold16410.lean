import DouchaTokenBudgetAlgebra16410

/-! An internal finite token set with actual row-owner graph determines
an ordinary positive-only BudgetTape. The model-omega invariant compares
its genuine unnormalized prefix fractions to exact owned-prefix sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 57000000
set_option maxRecDepth 19000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def TokenBefore (M : ZFCModel.{0}) (T owner i S : M.obj) : Prop :=
  ∀ x, M.mem x S ↔ M.mem x T ∧ ∃ j, M.atPair owner x j ∧ M.mem j i

def TokenFiber (M : ZFCModel.{0}) (T owner i S : M.obj) : Prop :=
  ∀ x, M.mem x S ↔ M.mem x T ∧ M.atPair owner x i

theorem dTokenBefore (M : ZFCModel.{0}) (T owner i S : Nat) :
    M.D (fun e => TokenBefore M (e T) (e owner) (e i) (e S)) := by
  unfold TokenBefore
  sets16410

theorem dTokenFiber (M : ZFCModel.{0}) (T owner i S : Nat) :
    M.D (fun e => TokenFiber M (e T) (e owner) (e i) (e S)) := by
  unfold TokenFiber
  sets16410

theorem token_before_exists (M : ZFCModel.{0}) (T owner i : M.obj) :
    ∃ S, TokenBefore M T owner i S := by
  exact M.cut T (push owner (M.env i))
    (fun e => ∃ j, M.atPair (e 1) (e 0) j ∧ M.mem j (e 2)) (by sets16410)

theorem token_fiber_exists (M : ZFCModel.{0}) (T owner i : M.obj) :
    ∃ S, TokenFiber M T owner i S := by
  exact M.cut T (push owner (M.env i))
    (fun e => M.atPair (e 1) (e 0) (e 2)) (D.atPair M 1 0 2)

theorem tagged_partition_equinum {A B T P : M.obj} (tag : Tagged M A B P)
    (cover : ∀ x, M.mem x T ↔ M.mem x A ∨ M.mem x B)
    (disj : ∀ x, M.mem x A → ¬M.mem x B) : M.Equinum P T := by
  let pred (s t : M.obj) := s = M.ordered M.empty t ∨ s = M.ordered M.one t
  obtain ⟨f,fr⟩ := M.relate P T (push M.empty (M.env M.one))
    (fun e => e 0 = M.ordered (e 2) (e 1) ∨ e 0 = M.ordered (e 3) (e 1)) (by sets16410)
  obtain ⟨g,gr⟩ := M.relate T P (push M.empty (M.env M.one))
    (fun e => e 1 = M.ordered (e 2) (e 0) ∨ e 1 = M.ordered (e 3) (e 0)) (by sets16410)
  change M.Rel P T f pred at fr
  change M.Rel T P g (fun t s => pred s t) at gr
  have pre (p t : M.obj) (hp : M.mem p P) (r : pred p t) :
      (p = M.ordered M.empty t ∧ M.mem t A) ∨ (p = M.ordered M.one t ∧ M.mem t B) := by
    rcases (tag p).mp hp with ⟨v,vA,eq⟩|⟨v,vB,eq⟩ <;> rcases r with h|h
    · exact .inl ⟨h,(ordered_inj (eq.symm.trans h)).2 ▸ vA⟩
    · exact (M.succ_ne _ (ordered_inj (eq.symm.trans h)).1.symm).elim
    · exact (M.succ_ne _ (ordered_inj (eq.symm.trans h)).1).elim
    · exact .inr ⟨h,(ordered_inj (eq.symm.trans h)).2 ▸ vB⟩
  refine antisymm (disjoint_codes fr ?_ ?_) (disjoint_codes gr ?_ ?_)
  · intro p hp
    rcases (tag p).mp hp with ⟨v,vA,e⟩|⟨v,vB,e⟩
    · exact ⟨v,(cover v).mpr (.inl vA),.inl e⟩
    · exact ⟨v,(cover v).mpr (.inr vB),.inr e⟩
  · intro p q t pp qq _ pt qt
    rcases pre _ _ pp pt with ⟨pe,pa⟩|⟨pe,pb⟩ <;> rcases pre _ _ qq qt with ⟨qe,qa⟩|⟨qe,qb⟩
    · exact pe.trans qe.symm
    · exact (disj _ pa qb).elim
    · exact (disj _ qa pb).elim
    · exact pe.trans qe.symm
  · intro t ht
    exact ((cover t).mp ht).elim
      (fun a => ⟨_, (tag _).mpr (.inl ⟨t,a,rfl⟩),.inl rfl⟩)
      (fun b => ⟨_, (tag _).mpr (.inr ⟨t,b,rfl⟩),.inr rfl⟩)
  · intro t u p _ _ pp ht hu
    rcases ht with h|h <;> rcases hu with e|e <;> exact (ordered_inj (h.symm.trans e)).2

theorem token_prefix_succ_partition {T owner m i V A S : M.obj}
    (F : M.Map owner T m) (finite : FiniteSet M T)
    (prev : TokenBefore M T owner i V) (row : TokenFiber M T owner i A)
    (next : TokenBefore M T owner (M.succ i) S) :
    ∃ TAG, Tagged M V A TAG ∧ M.Equinum TAG S := by
  obtain ⟨TAG,_,tag⟩ := finite_tagged_sum
    (finite_sub (fun x h => ((prev x).mp h).1) finite) (finite_sub (fun x h => ((row x).mp h).1) finite)
  have cover (t : M.obj) : M.mem t S ↔ M.mem t V ∨ M.mem t A := by
    constructor
    · rintro ht
      obtain ⟨inT,j,read,alt⟩ := (next t).mp ht
      rcases (M.mem_succ _ _).mp alt with h|e
      · exact .inl ((prev t).mpr ⟨inT,j,read,h⟩)
      · exact .inr ((row t).mpr ⟨inT,e ▸ read⟩)
    · rintro (prev'|row')
      · obtain ⟨inT,j,read,h⟩ := (prev t).mp prev'
        exact (next t).mpr ⟨inT,j,read,(M.mem_succ _ _).mpr (.inl h)⟩
      · obtain ⟨inT,read⟩ := (row t).mp row'
        exact (next t).mpr ⟨inT,i,read,(M.mem_succ _ _).mpr (.inr rfl)⟩
  have disj (t : M.obj) (p : M.mem t V) (q : M.mem t A) : False := by
    obtain ⟨_,j,read,lt⟩ := (prev t).mp p
    have eq := (map_at F read).symm.trans (map_at F ((row t).mp q).2)
    exact not_self M i (eq ▸ lt)
  exact ⟨TAG,tag,tagged_partition_equinum tag cover disj⟩

def RawTokenCharge (M : ZFCModel.{0}) (T owner D omega i b : M.obj) : Prop :=
  ∃ S a, TokenFiber M T owner i S ∧ M.mem a omega ∧ M.Equinum a S ∧ b = M.ordered a D

theorem dRawTokenCharge (M : ZFCModel.{0}) (T owner denom omega i b : Nat) :
    M.D (fun e => RawTokenCharge M (e T) (e owner) (e denom) (e omega) (e i) (e b)) := by
  unfold RawTokenCharge
  exact D.some (D.some ((dTokenFiber M (T+2) (owner+2) (i+2) 1).both
    ((D.atom M 0 (omega+2)).both ((D.equi M 0 1).both (D.orderedEq M (b+2) 0 (denom+2))))))

def RawTokenInvariant (M : ZFCModel.{0}) (T owner D totals i S cost : M.obj) : Prop :=
  TokenBefore M T owner i S → M.atPair totals i cost →
    ∃ a b, cost = M.ordered a b ∧ TokenMass M S D a b

theorem dRawTokenInvariant (M : ZFCModel.{0}) (T owner denom totals i S cost : Nat) :
    M.D (fun e => RawTokenInvariant M (e T) (e owner) (e denom) (e totals) (e i) (e S) (e cost)) := by
  unfold RawTokenInvariant
  exact (dTokenBefore M T owner i S).imp ((D.atPair M totals i cost).imp (D.some
    (D.some ((D.orderedEq M (cost+2) 1 0).both (dTokenMass M (S+2) (denom+2) 1 0)))))

theorem budget_prefix_pos {m Q cost totals i : M.obj} (hm : M.mem m M.omega)
    (T : BudgetTape M cost m Q totals) (it : M.mem i (M.succ m)) (nz : i ≠ M.empty) :
    PositiveCode M M.omega M.empty (M.app totals i) := by
  have iw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hm) _ it
  obtain ⟨x,_,e⟩ := (M.pred i iw).resolve_left nz
  exact e.symm ▸ (T.next x (insertion_predecessor_row hm (e ▸ it))).2.1

theorem genuine_token_budget {T owner m denom Q : M.obj}
    (hm : M.mem m M.omega) (Dw : M.mem denom M.omega) (Dp : denom ≠ M.empty)
    (Qprod : M.Product M.omega M.omega Q) (finite : FiniteSet M T)
    (O : M.Map owner T m) (onto : M.Onto owner T m) :
    ∃ cost totals, M.Map cost m Q ∧ BudgetTape M cost m Q totals ∧
      (∀ i, M.mem i m → ∃ (A : M.obj) (q : Radius M), TokenFiber M T owner i A ∧ q.den = denom ∧
        M.Equinum q.num A ∧ M.app cost i = M.ordered q.num q.den) ∧
      (∀ i, M.mem i (M.succ m) → ∀ S, TokenBefore M T owner i S →
        ∃ a b, M.app totals i = M.ordered a b ∧ TokenMass M S denom a b) := by
  let env := push T (push owner (push denom (M.env M.omega)))
  obtain ⟨cost,R⟩ := M.relate m Q env
    (fun e => RawTokenCharge M (e 2) (e 3) (e 4) (e 5) (e 0) (e 1))
    (dRawTokenCharge M 5 6 7 8 0 1)
  change M.Rel m Q cost (RawTokenCharge M T owner denom M.omega) at R
  obtain ⟨actual,C,rd⟩ := select R (fun i im => by
    obtain ⟨A,fr⟩ := token_fiber_exists M T owner i
    obtain ⟨a,aw,e⟩ := finite_sub (fun x h => ((fr x).mp h).1) finite
    exact ⟨_,(Qprod _).mpr ⟨a,denom,aw,Dw,rfl⟩, A,a,fr,aw,token_equinum_symm e,rfl⟩)
  have row (i : M.obj) (im : M.mem i m) :
      ∃ (A : M.obj) (q : Radius M), TokenFiber M T owner i A ∧ q.den = denom ∧
        M.Equinum q.num A ∧ M.app actual i = M.ordered q.num q.den := by
    obtain ⟨A,a,F,aw,e,code⟩ := rd i im
    obtain ⟨x,xT,xI⟩ := onto i im
    have ha : a ≠ M.empty := by
      obtain ⟨f,fm,_,_⟩ := token_equinum_symm e
      have hx : M.mem (M.app f x) a := (fm.2 x ((F x).mpr ⟨xT,xI ▸ (O.2 _ xT).2⟩)).1
      exact nonempty_set hx
    exact ⟨A,⟨a,denom,aw,Dw,ha,Dp⟩,F,rfl,e,code⟩
  obtain ⟨totals,BT⟩ := budget_tape_exists hm Qprod C (fun i im => by
    obtain ⟨_,r,_,_,_,eq⟩ := row i im
    exact eq.symm ▸ positive_code r)
  refine ⟨actual,totals,C,BT,row,?_⟩
  let Phi (i : M.obj) := M.mem i (M.succ m) → ∀ S cc, RawTokenInvariant M T owner denom totals i S cc
  have all : ∀ i, M.mem i M.omega → Phi i := by
    refine M.induct (push (M.succ m) (push T (push owner (push denom (M.env totals)))))
      (fun e => M.mem (e 0) (e 1) → ∀ S cc, RawTokenInvariant M (e 2) (e 3) (e 4) (e 5) (e 0) S cc)
      ((D.atom M 0 1).imp (D.every (D.every (dRawTokenInvariant M 4 5 6 7 2 1 0)))) ?_ ?_
    · change Phi M.empty
      intro _ S cc before here
      have es : S = M.empty := M.laws.ext _ _ (fun x =>
        ⟨fun h => by obtain ⟨_,j,_,bad⟩ := (before x).mp h; exact (M.laws.empty_spec j bad).elim,
          fun h => (M.laws.empty_spec _ h).elim⟩)
      have raw : cc = M.ordered M.empty M.one := (map_at BT.graph here).symm.trans BT.initial
      have emptyMass : TokenMass M M.empty denom M.empty M.one := by
        obtain ⟨L,hL⟩ := M.cartesian M.empty denom
        obtain ⟨R,hR⟩ := M.cartesian M.empty M.one
        have eq : L = R := M.laws.ext _ _ fun x => ⟨fun h => by
          obtain ⟨a,_,bad,_,_⟩ := (hL x).mp h; exact (M.laws.empty_spec a bad).elim,fun h => by
          obtain ⟨a,_,bad,_,_⟩ := (hR x).mp h; exact (M.laws.empty_spec a bad).elim⟩
        exact ⟨L,R,hL,hR,eq ▸ token_equinum_refl L⟩
      exact ⟨M.empty,M.one,raw,es.symm ▸ emptyMass⟩
    · intro i _ ih
      change Phi i at ih
      change Phi (M.succ i)
      intro ji S cc after here
      have im := insertion_predecessor_row hm ji
      have it := (M.mem_succ _ _).mpr (.inl im)
      obtain ⟨Before,br⟩ := token_before_exists M T owner i
      obtain ⟨oldNum,oldDen,eq,readMass⟩ := ih it _ _ br (BT.graph.2 _ it).2
      obtain ⟨A,r,fr,denR,rowEq,rc⟩ := row _ im
      have step := BT.next _ im
      rcases step.2.2 with ⟨zero,copy⟩|⟨a,b,c,d,u,v,base,ro,fin,rad,add⟩
      · have zi : i = M.empty := Classical.byContradiction (fun non => by
          obtain ⟨x,y,rw,pr⟩ := budget_prefix_pos hm BT it non
          exact pr.2.2.1 (ordered_inj (rw.symm.trans zero)).1)
        have same : A = S := M.laws.ext _ _ (fun x => by
          rw [fr x,after x]
          refine ⟨fun ⟨xt,ox⟩ => ⟨xt,i,ox,(M.mem_succ _ _).mpr (.inr rfl)⟩,?_⟩
          rintro ⟨xt,j,ox,jr⟩
          rcases (M.mem_succ _ _).mp jr with bad|ep
          · exact (M.laws.empty_spec _ (zi ▸ bad)).elim
          · exact ⟨xt,ep ▸ ox⟩)
        have H : TokenMass M S denom r.num r.den := by
          rw [← same,denR]
          exact token_mass_exact_denom rowEq
        exact ⟨r.num,r.den,((map_at BT.graph here).symm.trans copy).trans rc,H⟩
      · obtain ⟨oldA,oldB⟩ := ordered_inj (eq.symm.trans base)
        obtain ⟨rowA,rowB⟩ := ordered_inj (rc.symm.trans ro)
        obtain ⟨u',v',f,p⟩ := step.2.1
        obtain ⟨eu,ev⟩ := ordered_inj (f.symm.trans fin)
        let x := actual_radius rad
        let y := actual_radius (eu ▸ ev ▸ p)
        have sum : x.sum r y := (add_iff x r y).mp (rowA.symm ▸ rowB.symm ▸ add)
        obtain ⟨P,tag,e⟩ := token_prefix_succ_partition O finite br fr after
        have oldMass : TokenMass M Before denom a b := by rw [← oldA,← oldB]; exact readMass
        have mass := token_mass_tag (finite_sub (fun j h => ((br j).mp h).1) finite)
          (finite_sub (fun j h => ((fr j).mp h).1) finite) oldMass rowEq denR tag e sum
        exact ⟨u,v,(map_at BT.graph here).symm.trans fin,mass⟩
  intro i it S read
  exact all i (M.omega_ord.1 _ (M.laws.infinity.1.2 _ hm) _ it) it S _
    read (BT.graph.2 _ it).2

end IU16410.DouchaMixed

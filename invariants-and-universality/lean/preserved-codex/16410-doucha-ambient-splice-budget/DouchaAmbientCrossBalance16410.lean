import DouchaAmbientCommonMass16410

/-! Internal cross-balance at an actual ambient cursor. A kept row
increments both selected prefix codes; an omitted row increments
neither selected prefix. Every rebasing is an actual model bijection. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 85000000
set_option maxRecDepth 19000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem mass_cross_step {x y u v x' y' u' v' o p : M.obj}
    (h : CommonMassBalance M x y u v)
    (hx : BudgetStep M M.omega M.empty M.one x p x')
    (hu : BudgetStep M M.omega M.empty M.one u o u')
    (row : (BudgetUpdate M y o y' ∧ BudgetUpdate M v p v') ∨
      (p = o ∧ y' = y ∧ v' = v)) :
    CommonMassBalance M x' y' u' v' := by
  obtain ⟨D,A,B,C,E,P,Q,hD,D0,hA,hB,hC,hE,a,b,c,e,lr,rr,eq⟩ := h
  obtain ⟨k,W,K,O,kw,hW,WK,Kw,K0,fO,oMass⟩ := two_mass_add_reprice hD D0 (.inr hu.1)
  obtain ⟨A₁,B₁,C₁,E₁,P₁,Q₁,fa₁,fb₁,fc₁,fe₁,a₁,b₁,c₁,e₁,l₁,r₁,eq₁⟩ :=
    mass_balance_change_denom kw hW WK hA hB hC hE a b c e lr rr eq
  obtain ⟨j,H,J,S,jw,hH,HJ,Jw,J0,fS,sMass⟩ := two_mass_add_reprice Kw K0 (.inr hx.1)
  obtain ⟨A₂,B₂,C₂,E₂,P₂,Q₂,fa₂,fb₂,fc₂,fe₂,a₂,b₂,c₂,e₂,l₂,r₂,eq₂⟩ :=
    mass_balance_change_denom jw hH HJ fa₁ fb₁ fc₁ fe₁ a₁ b₁ c₁ e₁ l₁ r₁ eq₁
  obtain ⟨O',_,fO',oFinal⟩ := tape_mass_change_denom oMass fO jw hH HJ
  have appendStep (L R : M.obj) (fl : FiniteSet M L) (fr : FiniteSet M R) (aL aR : M.obj)
      (ml : TapeMass M J L aL) (mr : TapeMass M J R aR) (t : M.obj)
      (h : BudgetUpdate M aL aR t) :
      ∃ T, FiniteSet M T ∧ Tagged M L R T ∧ TapeMass M J T t := by
    obtain ⟨T,f,tag⟩ := finite_tagged_sum fl fr
    exact ⟨T,f,tag,tape_mass_budget_update fl fr ml mr tag h⟩
  obtain ⟨A₃,fa₃,aT,a₃⟩ := appendStep _ _ fa₂ fS _ _ a₂ sMass _ (.inl hx)
  rcases row with ⟨by',ev'⟩|⟨same,ey,ev⟩
  · obtain ⟨C₃,fc₃,cT,c₃⟩ := appendStep _ _ fc₂ fO' _ _ c₂ oFinal _ (.inl hu)
    obtain ⟨B₃,fb₃,bT,b₃⟩ := appendStep _ _ fb₂ fO' _ _ b₂ oFinal _ by'
    obtain ⟨E₃,fe₃,eT,e₃⟩ := appendStep _ _ fe₂ fS _ _ e₂ sMass _ ev'
    obtain ⟨PX,_,pl⟩ := finite_tagged_sum fa₃ fb₃
    obtain ⟨QX,_,qr⟩ := finite_tagged_sum fc₃ fe₃
    obtain ⟨P₂f,fp,hp⟩ := finite_tagged_sum fa₂ fb₂
    obtain ⟨Q₂f,fq,hq⟩ := finite_tagged_sum fc₂ fe₂
    obtain ⟨L,lf,hl⟩ := finite_tagged_sum fS fO'
    obtain ⟨R,rf,hr⟩ := finite_tagged_sum fO' fS
    obtain ⟨Pₓ,_,hlx⟩ := finite_tagged_sum fp lf
    obtain ⟨Qₓ,_,hrx⟩ := finite_tagged_sum fq rf
    have eqP := tagged_equinum hp l₂ (token_equinum_refl _) (token_equinum_refl _)
    have eqQ := tagged_equinum r₂ hq (token_equinum_refl _) (token_equinum_refl _)
    have exch := tagged_equinum hlx hrx (equinum_transitive eqP (equinum_transitive eq₂ eqQ))
      (tagged_swap_card hl hr)
    exact ⟨_,_,_,_,_,_,_,Jw,J0,fa₃,fb₃,fc₃,fe₃,a₃,b₃,c₃,e₃,pl,qr,
      equinum_transitive (tagged_interchange fa₂ fS fb₂ fO' aT bT hp hl pl hlx)
        (equinum_transitive exch (token_equinum_symm
          (tagged_interchange fc₂ fO' fe₂ fS cT eT hq hr qr hrx)))⟩
  · obtain ⟨C₃,fc₃,cT,c₃⟩ := appendStep _ _ fc₂ fS _ _ c₂ sMass _ (.inl (same ▸ hu))
    obtain ⟨P₂f,fp,hp⟩ := finite_tagged_sum fa₂ fb₂
    obtain ⟨Q₂f,fq,hq⟩ := finite_tagged_sum fc₂ fe₂
    obtain ⟨PX,_,pl⟩ := finite_tagged_sum fa₃ fb₂
    obtain ⟨QX,_,qr⟩ := finite_tagged_sum fc₃ fe₂
    obtain ⟨Pₓ,_,hlx⟩ := finite_tagged_sum fp fS
    obtain ⟨Qₓ,_,hrx⟩ := finite_tagged_sum fq fS
    obtain ⟨L,fl,hl⟩ := finite_tagged_sum fS fb₂
    obtain ⟨R,fr,hr⟩ := finite_tagged_sum fS fe₂
    obtain ⟨Lm,flm,hlm⟩ := finite_tagged_sum fb₂ fS
    obtain ⟨Rm,frm,hrm⟩ := finite_tagged_sum fe₂ fS
    obtain ⟨Pᵣ,_,hpr⟩ := finite_tagged_sum fa₂ fl
    obtain ⟨Qᵣ,_,hqr⟩ := finite_tagged_sum fc₂ fr
    obtain ⟨Pₘ,_,hpm⟩ := finite_tagged_sum fa₂ flm
    obtain ⟨Qₘ,_,hqm⟩ := finite_tagged_sum fc₂ frm
    have symP := equinum_transitive (tagged_reassociate aT hl pl hpr)
      (equinum_transitive (tagged_equinum hpr hpm (token_equinum_refl _) (tagged_swap_card hl hlm))
        (token_equinum_symm (tagged_reassociate hp hlm hlx hpm)))
    have symQ := equinum_transitive (tagged_reassociate cT hr qr hqr)
      (equinum_transitive (tagged_equinum hqr hqm (token_equinum_refl _) (tagged_swap_card hr hrm))
        (token_equinum_symm (tagged_reassociate hq hrm hrx hqm)))
    have eqP := tagged_equinum hp l₂ (token_equinum_refl _) (token_equinum_refl _)
    have eqQ := tagged_equinum r₂ hq (token_equinum_refl _) (token_equinum_refl _)
    have exch := tagged_equinum hlx hrx (equinum_transitive eqP (equinum_transitive eq₂ eqQ)) (token_equinum_refl _)
    exact ⟨_,_,_,_,_,_,_,Jw,J0,fa₃,fb₂,fc₃,fe₂,a₃,ey.symm ▸ b₂,c₃,ev.symm ▸ e₂,pl,qr,
      equinum_transitive symP (equinum_transitive exch (token_equinum_symm symQ))⟩

def RawSpliceBalance (M : ZFCModel.{0}) (w z one top cur na os oa ns k : M.obj) : Prop :=
  M.mem k top → ∀ j a b c d, M.atPair cur k j → M.atPair na k a → M.atPair os j b →
    M.atPair oa k c → M.atPair ns j d → CommonMassBalanceAt M w z one a b c d

theorem dRawSpliceBalance (M : ZFCModel.{0}) (w z one top cur na os oa ns k : Nat) :
    M.D (fun e => RawSpliceBalance M (e w) (e z) (e one) (e top) (e cur) (e na)
      (e os) (e oa) (e ns) (e k)) := by
  unfold RawSpliceBalance
  apply D.imp (D.atom M k top)
  iterate 5 apply D.every
  exact (D.atPair M (cur+5) (k+5) 4).imp ((D.atPair M (na+5) (k+5) 3).imp
    ((D.atPair M (os+5) 4 2).imp ((D.atPair M (oa+5) (k+5) 1).imp
      ((D.atPair M (ns+5) 4 0).imp (dCommonMassBalanceAt M (w+5) (z+5) (one+5) 3 2 1 0)))))

/-- Cross balance of the literal old/new ambient tapes and old/new
selected tapes at every internally indexed cut. -/
theorem ambient_budget_cross_balance {n m A ranks cur Q ao an so sn oa na os ns : M.obj}
    (hn : M.mem n M.omega) (hm : M.mem m M.omega)
    (I : M.Map ranks m A) (onto : M.Onto ranks m A)
    (order : ∀ i j, M.mem i m → M.mem j m → (M.mem i j ↔ M.mem (M.app ranks i) (M.app ranks j)))
    (C : M.Map cur (M.succ n) (M.succ m))
    (read : ∀ k, M.mem k (M.succ n) → CountCut M ranks m k (M.app cur k))
    (OA : BudgetTape M ao n Q oa) (NA : BudgetTape M an n Q na)
    (OS : BudgetTape M so m Q os) (NS : BudgetTape M sn m Q ns)
    (oldSel : ∀ j, M.mem j m → M.app so j = M.app ao (M.app ranks j))
    (newSel : ∀ k, M.mem k n → M.mem k A → M.app an k = M.app sn (M.app cur k))
    (unSel : ∀ k, M.mem k n → ¬M.mem k A → M.app an k = M.app ao k) :
    ∀ k, M.mem k (M.succ n) → CommonMassBalance M (M.app na k) (M.app os (M.app cur k))
      (M.app oa k) (M.app ns (M.app cur k)) := by
  let F (k : M.obj) := RawSpliceBalance M M.omega M.empty M.one (M.succ n) cur na os oa ns k
  let P (k : M.obj) := M.mem k (M.succ n) → CommonMassBalance M (M.app na k) (M.app os (M.app cur k))
    (M.app oa k) (M.app ns (M.app cur k))
  have pack (k : M.obj) : F k ↔ P k := by
    constructor
    · intro h kt
      have jM := (C.2 k kt).1
      exact h kt _ _ _ _ _ (C.2 _ kt).2 (NA.graph.2 _ kt).2 (OS.graph.2 _ jM).2
        (OA.graph.2 _ kt).2 (NS.graph.2 _ jM).2
    · intro h kt j a b c d jr ar br cr dr
      rw [← map_at NA.graph ar, ← map_at OS.graph br, ← map_at OA.graph cr, ← map_at NS.graph dr, ← map_at C jr]
      exact h kt
  let env := push M.omega (push M.empty (push M.one (push (M.succ n) (push cur (push na (push os (push oa (M.env ns))))))))
  have all : ∀ k, M.mem k M.omega → F k := by
    refine M.induct env (fun e => RawSpliceBalance M (e 1) (e 2) (e 3) (e 4) (e 5) (e 6)
      (e 7) (e 8) (e 9) (e 0)) (dRawSpliceBalance M 1 2 3 4 5 6 7 8 9 0) ?_ ?_
    · change F M.empty
      apply (pack M.empty).mpr
      intro ht
      have z := count_cut_at_start hm I (read _ ht) (fun j _ h => M.laws.empty_spec j h)
      rw [z,NA.initial,OS.initial,OA.initial,NS.initial]
      exact mass_balance_zero
    · intro k _ prev
      change F k at prev
      change F (M.succ k)
      apply (pack (M.succ k)).mpr
      intro st
      have kn := insertion_predecessor_row hn st
      have kt := (M.mem_succ _ _).mpr (.inl kn)
      have old := (pack _).mp prev kt
      have advance := count_cut_advance hm I onto order (read _ kt) (read _ st)
      apply mass_cross_step old (NA.next _ kn) (OA.next _ kn)
      classical
      by_cases hit : M.mem k A
      · obtain ⟨mem,key,next⟩ := advance.1 hit
        have orow := (oldSel _ mem).trans (congrArg (M.app ao) key)
        have nrow := newSel _ kn hit
        exact .inl ⟨.inl (by rw [next,← orow]; exact OS.next _ mem),
          .inl (by rw [next,nrow]; exact NS.next _ mem)⟩
      · have next := advance.2 hit
        exact .inr ⟨unSel _ kn hit,congrArg (M.app os) next,congrArg (M.app ns) next⟩
  exact fun k kt => (pack k).mp (all k (M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ kt)) kt

end IU16410.DouchaMixed

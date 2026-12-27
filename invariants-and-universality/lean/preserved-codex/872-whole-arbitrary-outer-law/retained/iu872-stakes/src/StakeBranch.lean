import StakeCut

/-! Every surviving history splits into two weighted child histories.
An absent child gets no slots. The second-player construction uses the
least positive response stakes in the ledger, including empty banks. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d i j k : BN M}
local notation "D₂" => h.stDouble
local notation "D₄" => h.stFour
variable {T R A C x y n m u v t w z p q s l r : V} {b' : Bool}

def Stock (second : Bool) (A x y n : V) (d c : BN M) :=
  ∃ a : BN M, Bud M A x y n a.val d.val ∧
    (if second then S (a ⊞ c) ≼ d else c ≼ a)

def Sprout (second : Bool) (A y n z : V) (d c : BN M) :=
  Z ≺ c → ∃ u v, h.Stock second A u v (M.succ n) d c ∧ M.Same n y v ∧ M.App v n z

theorem st_quote_first (str : h.StakeStrategy T R false) (tab : h.IsLedger R A)
    (node : Bud M A x y n a.val d.val)
    (xw : M.App x n w) (p : BN M) (hz : M.E z M.N)
    (read : h.StakeRead w z p.val (D₂ d).val) : Cheapest M A x y n z p.val := by
  obtain ⟨path,hn,g,at'⟩ := (tab _ _ _ _ _).mp node.1
  obtain ⟨_,hy⟩ := str.typed _ _ path
  constructor
  · obtain ⟨v,hv,vz,sy⟩ := h.patch_stream hy hn hz
    obtain ⟨u,e⟩ := str.first rfl v hv
    have same := str.one rfl _ _ _ _ _ path e hn sy
    have sx := same_cut same (show M.Sub n (M.succ n) from fun _ i => h.succ.mpr (.inl i))
    have played := h.st_play_same hn sx sy g
    have now := (h.st_at_next (str.typed _ _ e).1 hv hn ((same _ h.ord_next _).mp xw) vz).mpr read
    refine ⟨u,v,(D₂ d).val,(tab _ _ _ _ _).mpr ⟨e,h.ind.2 _ hn,?_,now⟩,sx,sy,vz⟩
    exact h.st_play_succ played (h.st_forced str e hn played) ⟨_,_,now⟩
  · rintro t ⟨u,v,q,kid,_,sy,vz⟩
    obtain ⟨e,_,_,st⟩ := (tab _ _ _ _ _).mp kid
    obtain ⟨hu,hv⟩ := str.typed _ _ e
    have same := str.one rfl _ _ _ _ _ path e hn sy
    have now := (h.st_at_next hu hv hn ((same _ h.ord_next _).mp xw) vz).mpr read
    obtain ⟨rfl,rfl⟩ := h.st_at_unique hu hv st now
    exact fun _ i => i

theorem st_offer_two (str : h.StakeStrategy T R true) (tab : h.IsLedger R A)
    (node : Bud M A x y n a.val d.val)
    (li : i ≼ D₂ d) (lj : j ≼ D₂ d) (sum : i ⊞ j = D₄ a) :
    Quotes M A x y n M.zero i.val ∨ Quotes M A x y n (M.succ M.zero) j.val := by
  obtain ⟨path,hn,g,at'⟩ := (tab _ _ _ _ _).mp node.1
  obtain ⟨u,v,e,sx,sy,uw⟩ := h.st_continue str path hn (h.stCode (D₂ d) i j).property
  obtain ⟨hu,hv⟩ := str.typed _ _ e
  have played := h.st_play_same hn sx sy g
  have off := (h.st_offered hu hv (h.st_at_same sx sy at') uw).mpr
    ((h.st_deal a d).mpr ⟨i,j,li,lj,sum,rfl⟩)
  obtain ⟨p,q,st⟩ := h.st_answer str e hn played off
  have nxt := (tab _ _ _ _ _).mpr ⟨e,h.ind.2 _ hn,
    h.st_play_succ played off ⟨p,q,st⟩,st⟩
  obtain ⟨z,_,vz,_⟩ := (h.space_iff.mp hv).2 _ hn
  obtain ⟨_,_,alt⟩ := (h.st_read _ _ _).mp ((h.st_at_next hu hv hn uw vz).mp st)
  rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨u,v,q,nxt,sx,sy,vz⟩
  · exact .inr ⟨u,v,q,nxt,sx,sy,vz⟩

theorem st_sprout_two (str : h.StakeStrategy T R true) (tab : h.IsLedger R A)
    (node : Bud M A x y n a.val d.val)
    (cut : i ≺ D₂ d → Cheapest M A x y n z (S i).val)
    (room : Z ≺ j → S (S i) ⊞ j ≼ D₂ d) :
    h.Sprout true A y n z (D₂ d) j := by
  intro pos
  have lt : i ≺ D₂ d :=
    h.st_sle.mp (st_trans (h.st_le (a:=S i) (b:=S (S i)) h.ord_next)
      (st_trans (h.st_grow _ _) (room pos)))
  obtain ⟨u,v,kid,_,sy,vz⟩ := h.st_take str tab node (cut lt)
  refine ⟨u,v,⟨S i,kid,?_⟩,sy,vz⟩
  change S (S i ⊞ j) ≼ D₂ d
  rw [← h.st_sadd]
  exact room pos

theorem st_branch (str : h.StakeStrategy T R b') (tab : h.IsLedger R A)
    (live : h.Stock b' A x y n d c) :
    ∃ i j, D₄ c ≼ i ⊞ j ∧ h.Sprout b' A y n M.zero (D₂ d) i ∧
      h.Sprout b' A y n (M.succ M.zero) (D₂ d) j := by
  obtain ⟨a,node,cap⟩ := live
  cases b'
  · change c ≼ a at cap
    obtain ⟨path,hn,g,at'⟩ := (tab _ _ _ _ _).mp node.1
    obtain ⟨hx,hy⟩ := str.typed _ _ path
    obtain ⟨w,_,xw,_⟩ := (h.space_iff.mp hx).2 _ hn
    have off := (h.st_offered hx hy at' xw).mp (h.st_forced str path hn g)
    obtain ⟨i,j,_,_,sum,rfl⟩ := (h.st_deal a d).mp off
    refine ⟨i,j,by rw [sum]; exact h.st_four_le cap,?_,?_⟩
    · intro pos
      have low := h.st_quote_first str tab node xw i h.ind.1
        ((h.st_read _ _ _).mpr ⟨rfl,pos,.inl ⟨rfl,rfl⟩⟩)
      obtain ⟨u,v,kid,_,sy,vz⟩ := h.st_take str tab node low
      exact ⟨u,v,⟨i,kid,show i ≼ i from fun _ e => e⟩,sy,vz⟩
    · intro pos
      have low := h.st_quote_first str tab node xw j (h.ind.2 _ h.ind.1)
        ((h.st_read _ _ _).mpr ⟨rfl,pos,.inr ⟨rfl,rfl⟩⟩)
      obtain ⟨u,v,kid,_,sy,vz⟩ := h.st_take str tab node low
      exact ⟨u,v,⟨j,kid,show j ≼ j from fun _ e => e⟩,sy,vz⟩
  · change S (a ⊞ c) ≼ d at cap
    obtain ⟨p,hp,lp,cp⟩ := h.st_cut str tab node.1 M.zero
    obtain ⟨q,hq,lq,cq⟩ := h.st_cut str tab node.1 (M.succ M.zero)
    have cuts : p ⊞ q ≺ D₄ a := by
      apply h.st_offer hp hq
      intro i j li lj e
      exact (h.st_offer_two str tab node li lj e).imp (lp i) (lq j)
    obtain ⟨i,di,ri⟩ := h.st_rest (D₂ d) p
    obtain ⟨j,dj,rj⟩ := h.st_rest (D₂ d) q
    exact ⟨i,j,h.st_capacity cap cuts di dj,h.st_sprout_two str tab node cp ri,
      h.st_sprout_two str tab node cq rj⟩

theorem st_root (str : h.StakeStrategy T R b') (tab : h.IsLedger R A) :
    ∃ x y, h.Stock b' A x y M.zero (S (S (S (S Z)))) (S Z) := by
  obtain ⟨t,ft,_⟩ := h.const_fun M.N h.ind.1
  have ht : M.E t h.reals := h.space_iff.mpr ft
  have both : ∃ x y, M.App R x y := by
    cases b'
    · obtain ⟨x,p⟩ := str.first rfl _ ht
      exact ⟨x,t,p⟩
    · obtain ⟨y,p⟩ := str.last rfl _ ht
      exact ⟨t,y,p⟩
  obtain ⟨x,y,p⟩ := both
  refine ⟨x,y,S (S Z),⟨(tab _ _ _ _ _).mpr ⟨p,h.ind.1,fun _ e => (h.empty e).elim,
    h.st_at_zero x y⟩, fun _ e => (h.empty e).elim⟩,?_⟩
  cases b'
  · exact fun _ e => h.succ.mpr (.inl e)
  · change S (S (S Z) ⊞ S Z) ≼ S (S (S (S Z)))
    rw [h.st_succ,h.st_zero]
    exact fun _ e => e

end
end IU872.ZF.Ops.Model


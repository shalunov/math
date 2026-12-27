import StakeLedger

/-! At a fixed position a selected child stake determines the entire
offer. This is also true when the strategy acts second. -/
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

variable (str : h.StakeStrategy T R b') (tab : h.IsLedger R A)
include str tab

theorem st_child (node : Ledger M A x y n a.val d.val)
    (kid : Ledger M A u v (M.succ n) p q)
    (sx : M.Same n x u) (sy : M.Same n y v) (vz : M.App v n z) :
    ∃ i j, i ≼ D₂ d ∧ j ≼ D₂ d ∧ i ⊞ j = D₄ a ∧
      M.App u n (h.stCode (D₂ d) i j).val ∧ q = (D₂ d).val ∧ M.E M.zero p ∧
      ((z = M.zero ∧ p = i.val) ∨ (z = M.succ M.zero ∧ p = j.val)) := by
  obtain ⟨_,hn,_,st⟩ := (tab _ _ _ _ _).mp node
  obtain ⟨e,_,g,f⟩ := (tab _ _ _ _ _).mp kid
  obtain ⟨hu,hv⟩ := str.typed _ _ e
  obtain ⟨w,_,uw,_⟩ := (h.space_iff.mp hu).2 _ hn
  have deal := (h.st_offered hu hv (h.st_at_same sx sy st) uw).mp (g _ h.ord_next).1
  obtain ⟨i,j,li,lj,eq,rfl⟩ := (h.st_deal a d).mp deal
  exact ⟨i,j,li,lj,eq,uw,(h.st_read _ _ _).mp ((h.st_at_next hu hv hn uw vz).mp f)⟩

theorem st_quote_bound (node : Ledger M A x y n a.val d.val) (e : Quotes M A x y n z p) :
    M.E p M.N ∧ M.E M.zero p ∧ M.Sub p (D₂ d).val := by
  obtain ⟨_,_,_,k,b,c,t⟩ := e
  obtain ⟨i,j,li,lj,_,_,_,pos,alt⟩ := h.st_child str tab node k b c t
  rcases alt with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact ⟨i.property,pos,li⟩
  · exact ⟨j.property,pos,lj⟩

theorem st_cut (node : Ledger M A x y n a.val d.val) (z : V) :
    ∃ p, p ≼ D₂ d ∧ (∀ x' : BN M, Quotes M A x y n z x'.val → p ≺ x') ∧
      (p ≺ D₂ d → Cheapest M A x y n z (S p).val) := by
  obtain ⟨B,eb⟩ := h.sep M.N (Quotes M A x y n z) (by unfold Quotes Ledger Same; zf_form)
  have typed (i) (hi : M.E i B) := h.st_quote_bound str tab node ((eb _).mp hi).2
  obtain ⟨p,hp,low,hit⟩ := h.st_min (D₂ d) typed
  refine ⟨p,hp,fun t e => low _ ((eb _).mpr ⟨t.property,e⟩),?_⟩
  intro less
  refine ⟨((eb _).mp (hit less)).2,?_⟩
  intro t e
  have ht := (h.st_quote_bound str tab node e).1
  exact h.st_sle.mpr (low ⟨t,ht⟩ ((eb _).mpr ⟨ht,e⟩))

omit str in
theorem st_trim_same (node : Bud M A x y n p q)
    (sx : M.Same n x u) (sy : M.Same n y v) :
    Trim M A u v n := by
  obtain ⟨path,hn,g,_⟩ := (tab _ _ _ _ _).mp node.1
  have same (i) (hi : M.E i n) := h.restrict_succ hn hi
  intro i hi t j k vt nxt w tw
  have cut := same i hi
  have sn := h.ind.2 _ ((h.nat_props hn).1 _ hi)
  have fg : h.Played x y (M.succ i) := fun a ha => g _ (cut _ ha)
  have old : Ledger M A x y (M.succ i) j k :=
    (tab _ _ _ _ _).mpr ⟨path,sn,fg,h.st_at_same (same_flip (same_cut sx cut))
      (same_flip (same_cut sy cut)) ((tab _ _ _ _ _).mp nxt).2.2.2⟩
  apply node.2 i hi t j k ((sy _ hi _).mpr vt) old
  obtain ⟨a,b,d,bud,sa,sb,vb⟩ := tw
  have sub := (h.nat_props hn).2 _ hi
  exact ⟨a,b,d,bud,same_join (same_cut sx sub) sa,same_join (same_cut sy sub) sb,vb⟩

theorem st_take (node : Bud M A x y n a.val d.val)
    (e : Cheapest M A x y n z p) :
    ∃ u v, Bud M A u v (M.succ n) p (D₂ d).val ∧
        M.Same n x u ∧ M.Same n y v ∧ M.App v n z := by
  obtain ⟨⟨u,v,q,kid,sx,sy,vz⟩,low⟩ := e
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := h.st_child str tab node.1 kid sx sy vz
  obtain ⟨path,_,_,at'⟩ := (tab _ _ _ _ _).mp kid
  obtain ⟨hu,hv⟩ := str.typed _ _ path
  refine ⟨u,v,⟨kid,?_⟩,sx,sy,vz⟩
  intro i hi t j k vt nxt w tw
  rcases h.succ.mp hi with e|rfl
  · exact h.st_trim_same tab node sx sy i e t j k vt nxt w tw
  obtain rfl := h.app_unique (h.space_iff.mp hv) vt vz
  obtain ⟨rfl,rfl⟩ := h.st_at_unique hu hv ((tab _ _ _ _ _).mp nxt).2.2.2 at'
  apply low
  obtain ⟨a,b,d,bud,sa,sb,vb⟩ := tw
  exact ⟨a,b,d,bud,same_join sx sa,same_join sy sb,vb⟩

theorem st_prefix (node : Bud M A x y n p q) (hm : M.E m M.N) (sub : M.Sub m n) :
    ∃ a d : BN M, Bud M A x y m a.val d.val ∧ Z ≺ a ∧ a ≼ d := by
  obtain ⟨path,_,played,_⟩ := (tab _ _ _ _ _).mp node.1
  have ok : h.Played x y m := fun i hi => played i (sub _ hi)
  obtain ⟨a,d,at',pos,le⟩ := h.st_live str path hm ok
  exact ⟨a,d,⟨(tab _ _ _ _ _).mpr ⟨path,hm,ok,at'⟩,fun i hi => node.2 _ (sub _ hi)⟩,pos,le⟩

end
end IU872.ZF.Ops.Model


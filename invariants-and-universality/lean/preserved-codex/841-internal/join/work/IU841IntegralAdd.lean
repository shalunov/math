import IU841ApproxAdd
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}


theorem supAdd (h : d.Inputs K) (l : d.law (allY X) L) (vx : Value d X L f x)
    {a b c : Money h.zf} (ax : matchCut d x a.val)
    (upper : ∀ (i : NatI h.zf) (u v : NatI h.zf → Money h.zf),
      Layers h X L f i u → Sums h.zf u v → approx h i v + b ≤ c) : a + b ≤ c := by
  obtain ⟨u,p⟩ := layers h l f 0
  obtain ⟨v,q⟩ := sumsExist h.zf p.trace
  have bc := (le_add_of_nonneg_left (Mass.nn _)).trans (upper _ _ _ p q)
  obtain ⟨r,e⟩ := cashSub h.zf b c bc
  rw [← e,add_comm a]
  exact add_le_add (le_refl _) (valueLe h l vx ax (by
    intro i u' v' p' q'
    have bound := upper i u' v' p' q'
    rw [← e,add_comm _ b] at bound
    exact le_of_add_le_add_left bound))

theorem integralAdd (h : d.Inputs K) (l : d.law (allY X) L)
    (small : ∀ t, ap L X t → le t d.I)
    (ff : fn (el X) d.num f) (fg : fn (el X) d.num g) (fs : fn (el X) d.num s)
    (point : ∀ x a b c, ap f x a → ap g x b → ap s x c → d.plus a b c ∧ le c d.I)
    (vx : Value d X L f x) (vy : Value d X L g y) (vr : Value d X L s r) :
    d.plus x y r := by
  obtain ⟨a,fa⟩ := realize h vx.1
  obtain ⟨b,fb⟩ := realize h vy.1
  obtain ⟨c,fc⟩ := realize h vr.1
  have ax : matchCut d x a.val := (matchIff h).mpr ⟨vx.1,a.ok,fa⟩
  have by' : matchCut d y b.val := (matchIff h).mpr ⟨vy.1,b.ok,fb⟩
  have cr : matchCut d r c.val := (matchIff h).mpr ⟨vr.1,c.ok,fc⟩
  obtain ⟨m,cm⟩ := toCuts h (allNamed h.zf X) l.1
  have lm := (cm.law h ((zf842 h.zf).fullField X)).mp l
  obtain ⟨t,⟨_,xt⟩,_⟩ := l.1.2 X (fun _ z => z)
  have sm : IU842.mass (zf842 h.zf) m X ≤ 1 := (matchOrder h (cutMassAt h cm lm xt) (matchOne h Mass.isOne)).mp (small _ xt)
  apply (fitsSum h (hx := vx.1) (hy := vy.1) (hv := vr.1) fa fb fc).mpr
  apply le_antisymm
  · obtain ⟨p,pm,_,ep⟩ := mesh h l ff
    obtain ⟨q,qm,_,eq⟩ := mesh h l fg
    apply supAdd h l vx ax
    intro n u v un vn
    rw [add_comm]
    apply supAdd h l vy by'
    intro j w z wj zj
    let i := max n j
    obtain ⟨u',ui⟩ := layers h l f i
    obtain ⟨v',vi⟩ := sumsExist h.zf ui.trace
    obtain ⟨w',wi⟩ := layers h l g i
    obtain ⟨z',zi⟩ := sumsExist h.zf wi.trace
    obtain ⟨r',ri⟩ := layers h l s i
    obtain ⟨t',ti⟩ := sumsExist h.zf ri.trace
    rw [add_comm,← ep _ _ _ un vn,← eq _ _ _ wj zj]
    apply (add_le_add (pm (show n ≤ i from le_max_left _ _))
      (qm (show j ≤ i from le_max_right _ _))).trans
    rw [ep _ _ _ ui vi,eq _ _ _ wi zi]
    exact (approxAdd cm lm sm ff fg fs point ui vi wi zi ri ti).1.trans (approxLe ri ti vr cr)
  · apply valueLeLate h l fs vr cr
    intro j i r' t' ji ri ti
    obtain ⟨u',ui⟩ := layers h l f i
    obtain ⟨v',vi⟩ := sumsExist h.zf ui.trace
    obtain ⟨w',wi⟩ := layers h l g i
    obtain ⟨z',zi⟩ := sumsExist h.zf wi.trace
    apply (approxAdd cm lm sm ff fg fs point ui vi wi zi ri ti).2.trans
    refine add_le_add (add_le_add (approxLe ui vi vx ax) (approxLe wi zi vy by')) ?_
    apply Mass.realLe
    change 1 * j.next ≤ 1 * Dn h i
    rw [one_mul,one_mul]
    exact NN.nextLe (lt_of_le_of_lt ji (denomLarge h i))
end
end IU841.Link

import IU844Join
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n l r u v h B d N K D S : Num A}
variable {b R Y U a p s X E T W Z V Q J F g μ y t : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 7800


theorem Coherent.paste {f h : M} (sch : WordSchedule A μ) (d : Disj U V)
    (mf : Graph f U) (mh : Graph h V) (join : Union f h g)
    (tw : Sub V W) (so : Solid W (rad (n+1)).val U)
    (cf : Coherent μ l.val f) (ch : Coherent μ l.val h)
    (pr : ∀ x y, App g x y → PrefixEq s y n.val) : Coherent μ l.val g := by
  intro a m x y r z al am xr yz xy c
  by_cases an : a ∈ᵐ n.val
  · exact ((pr x r xr).symm.trans (pr y z yz)) a an c
  let k : Num A := ⟨a,A.zf.natSub A.hw l.mem a al⟩
  have nk : n ≤ k := le_of_not_gt an
  obtain rfl := sch.1.1.unique am (sch.2 k)
  have p := xy.shorten (rad_mono (add_le_add_left nk 1))
  rcases (join.app x r).1 xr with xf|xh <;> rcases (join.app y z).1 yz with yf|yh
  · exact cf _ _ _ _ _ _ al (sch.2 k) xf yf xy c
  · exact False.elim (d y (so x y (mf.domain xf) (tw _ (mh.domain yh)) p) (mh.domain yh))
  · exact False.elim (d x (so y x (mf.domain yf) (tw _ (mh.domain xh)) p.symm) (mh.domain xh))
  · exact ch _ _ _ _ _ _ al (sch.2 k) xh yh xy c

theorem Output.merge {J₀ J₁ s₀ s₁ : M} (sch : WordSchedule A μ)
    (d : Disj U V) (un : Union U V T) (dj : Disj J₀ J₁) (uj : Union J₀ J₁ J)
    (tw : Sub V W) (so : Solid W (rad (n+1)).val U)
    (p₀ : PrefixEq s₀ s n.val) (p₁ : PrefixEq s₁ s n.val)
    (o₀ : Output A.w r.val D.val R p μ l.val Y (n+1).val s₀ J₀ U)
    (o₁ : Output A.w r.val D.val R p μ l.val Y (n+1).val s₁ J₁ V) :
    Output A.w r.val D.val R p μ l.val Y n.val s J T := by
  obtain ⟨f,mf,pf,cf,wf⟩ := o₀
  obtain ⟨h,mh,ph,ch,wh⟩ := o₁
  obtain ⟨g,join⟩ := A.zf.union₂ f h
  have mg := mf.merge mh d un join
  have pr : ∀ x y, App g x y → PrefixEq s y n.val := by
    intro x y gy
    rcases (join.app _ _).1 gy with a|a
    · exact p₀.symm.trans ((pf x y a).shorten (Num.succ_lt n).le)
    · exact p₁.symm.trans ((ph x y a).shorten (Num.succ_lt n).le)
  exact ⟨g,mg,pr,Coherent.paste (l := l) (n := n) sch d mf.1 mh.1 join tw so cf ch pr,
    Paid.join (r := r) (D := D) wf wh d un dj uj mg.1 mf.1 mh.1 join⟩

theorem Matching.push {k z : M} (mp : Maps p K.val Y) (fy : FuncSpace l.val b Y)
    (js : Sub J K.val) (ms : Maps s n.val b)
    (ma : Matching p n.val s J) (bit : z ∈ᵐ b)
    (ok : ∀ i y, i ∈ᵐ J → App p i y → App y n.val z) (sh : Succ n.val k) :
    ∃ t, Maps t k b ∧ PrefixEq t s n.val ∧ Matching p k t J := by
  obtain ⟨t,mt,pr,app⟩ := A.zf.append ms sh bit
  refine ⟨t,mt,pr,?_⟩
  intro i y ij iy x xk c
  rcases (sh x).1 xk with xn|rfl
  · exact (pr.trans (ma i y ij iy)) x xn c
  · have my := (fy y).1 (mp.2 i y (js i ij) iy)
    have yz := ok i y ij iy
    exact ⟨fun a => (mt.1.unique app a) ▸ yz,fun a => (my.1.unique yz a) ▸ app⟩

end IU844

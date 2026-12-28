import IU4102PathDemand
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N e X p O Z N₀ z₀ i₁ i₂ i₃ R' k x : V}

/-- The signed finite basis refines every physical cylinder. The induction
is over the model's own natural numbers, including unused positions. -/
theorem RawObservations.nearBasic (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (obs : RawObservations w a X O Z N₀ z₀ i₁ i₂ i₃) (basis : Basic w X R')
    (signed : ∀ i, i ∈ w → (∃ j, j ∈ w ∧ ∀ x, row R' j x ↔ row O i x) ∧
      (∃ j, j ∈ w ∧ ∀ x, row R' j x ↔ x ∈ X ∧ ¬ row O i x))
    (join : ∀ i j, i ∈ w → j ∈ w → ∃ d, d ∈ w ∧ ∀ x, row R' d x ↔ row R' i x ∧ row R' j x)
    (kw : k ∈ w) (xx : x ∈ X) :
    ∃ j, j ∈ w ∧ row R' j x ∧ ∀ y, row R' j y → Near w I z o N k x y := by
  have inside {j y : V} (hy : row R' j y) : y ∈ X := by
    obtain ⟨U,jU,yU⟩ := hy
    exact (typed basis.1 jU).2 y yU
  have rx := (chart.space x).mp xx
  have single (i m n : V) (ia : i ∈ a) (mw : m ∈ w) (nw : n ∈ w) :
      ∃ j, j ∈ w ∧ row R' j x ∧ ∀ y r s, row R' j y → rel x i m r → rel y i m s →
        (ColumnZero i r n ↔ ColumnZero i s n) ∧ (lim i → ∀ d, val r n d ↔ val s n d) := by
    by_cases si : ∃ h, succ h i
    · obtain ⟨h,hi⟩ := si
      obtain ⟨d,dw,_⟩ := hw.1.1
      obtain ⟨b,bw,co⟩ := obs.plan.onto i m n d ia mw nw dw
      obtain ⟨j,jw,jx,read⟩ : ∃ j, j ∈ w ∧ row R' j x ∧ ∀ y, row R' j y →
          (row O b x ↔ row O b y) := by
        by_cases bx : row O b x
        · obtain ⟨j,jw,pos⟩ := (signed b bw).1
          exact ⟨j,jw,(pos x).mpr bx,fun y jy => iff_of_true bx ((pos y).mp jy)⟩
        obtain ⟨j,jw,neg⟩ := (signed b bw).2
        exact ⟨j,jw,(neg x).mpr ⟨xx,bx⟩,fun y jy => iff_of_false bx ((neg y).mp jy).2⟩
      refine ⟨j,jw,jx,?_⟩
      rintro y r s jy ⟨_,xf,mr⟩ ⟨_,yg,ms⟩
      have ry := (chart.space y).mp (inside jy)
      have left := (obs.coordinate bw co xx).trans (rawTestBit rx xf mr hi)
      have right := (obs.coordinate bw co (inside jy)).trans (rawTestBit ry yg ms hi)
      exact ⟨(succBit hi r n).trans (left.symm.trans ((read y jy).trans
        (right.trans (succBit hi s n).symm))),fun li => (li.2 ⟨h,hi⟩).elim⟩
    have digit : void i ∨ lim i := Classical.or_iff_not_imp_left.mpr fun nz => ⟨nz,si⟩
    obtain ⟨r,xr⟩ := rx.cellAt ia mw
    have gr := rx.digitMap H hw digit xr
    obtain ⟨d,nd⟩ := total gr nw
    obtain ⟨b,bw,co⟩ := obs.plan.onto i m n d ia mw nw (typed gr nd).2
    obtain ⟨j,jw,pos⟩ := (signed b bw).1
    obtain ⟨f,xf,mr⟩ := xr
    have bx := (obs.coordinate bw co xx).mpr ((rawTestDigit rx xf (rx.roster xf) mr digit).mpr nd)
    refine ⟨j,jw,(pos x).mpr bx,?_⟩
    intro y r' s jy xr' ys
    cases rx.cellUnique (show rel x i m r from ⟨f,xf,mr⟩) xr'
    have ry := (chart.space y).mp (inside jy)
    have gs := ry.digitMap H hw digit ys
    obtain ⟨g,yg,ms⟩ := ys
    have sd := (rawTestDigit ry yg (ry.roster yg) ms digit).mp
      ((obs.coordinate bw co (inside jy)).mp ((pos y).mp jy))
    have same (v : V) : val r n v ↔ val s n v :=
      ⟨fun h => unique gr nd h ▸ sd,fun h => unique gs sd h ▸ nd⟩
    refine ⟨?_,fun _ => same⟩
    simp only [ColumnZero,digit,si,true_and,false_and,or_false]
    exact exists_congr fun v => and_congr (same v) Iff.rfl
  refine stepInduction H hw
    (fun b => ∃ j, j ∈ w ∧ row R' j x ∧ ∀ y, row R' j y → Near w I z o N b x y)
    (ex (both (.mem 0 2) (both (rowF 8 0 7) (.all (.imp (rowF 9 1 0)
      (nearF 3 4 5 6 7 2 8 0))))))
    (push w (push I (push z (push o (push N (push x fun _ => R'))))))
    (by intro; simp only [exS,andS,sat,rowS,nearS,push]) ?_ ?_ k kw
  · intro b _ zb
    obtain ⟨j,jw,jx⟩ := basis.2.1 x xx
    exact ⟨j,jw,jx,fun _ _ l _ _ _ _ _ lb => (zb l lb).elim⟩
  rintro b c _ _ bc ⟨j,jw,jx,old⟩
  by_cases used : Occupied w I z o N b
  · obtain ⟨i,m,n,pos⟩ := used
    obtain ⟨_,ia,mw,nw⟩ := pos.extent bank
    obtain ⟨l,lw,lx,now⟩ := single i m n ia mw nw
    obtain ⟨d,dw,inter⟩ := join j l jw lw
    refine ⟨d,dw,(inter x).mpr ⟨jx,lx⟩,?_⟩
    intro y dy t i' m' n' r s tc pos' xr ys
    obtain ⟨jy,ly⟩ := (inter y).mp dy
    rcases (bc t).mp tc with tb|rfl
    · exact old y jy t i' m' n' r s tb pos' xr ys
    obtain ⟨rfl,rfl,rfl⟩ := pos.fixed num bank pos'
    exact now y r s ly xr ys
  refine ⟨j,jw,jx,?_⟩
  intro y jy t i m n r s tc pos
  rcases (bc t).mp tc with tb|rfl
  · exact old y jy t i m n r s tb pos
  exact (used ⟨i,m,n,pos⟩).elim

#print axioms RawObservations.nearBasic
end IU4102.Native

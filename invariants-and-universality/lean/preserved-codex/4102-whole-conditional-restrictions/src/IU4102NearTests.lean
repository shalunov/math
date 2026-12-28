import IU4102ReadRows
import IU4102DiagramTests
import IU4102MatchCell
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o e N X p O Z N₀ z₀ i₁ i₂ i₃ j : V}

/-- One original basis row depends on at most one physical position.
For a nonempty row its witness supplies the bounds on the decoded indices. -/
theorem RawObservations.singleControlled (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (obs : RawObservations w a X O Z N₀ z₀ i₁ i₂ i₃) (jw : j ∈ w) :
    ∃ k, k ∈ w ∧ ∀ x y, x ∈ X → y ∈ X →
      Near w I z o N k x y → (row O j x ↔ row O j y) := by
  by_cases hit : ∃ D, D ∈ X ∧ row O j D
  · obtain ⟨D,dx,U,ju,du⟩ := hit
    rcases ((obs.read j U).mp ju).2 with ⟨i,m,n,v,co,cy⟩|⟨_,rfl⟩
    · obtain ⟨f,d,df,md,test⟩ := ((cy D).mp du).2
      have rd := (chart.space D).mp dx
      have ia := (typed rd.family df).1
      obtain ⟨mw,shape⟩ := typed (rd.roster df) md
      have nw : n ∈ w := by
        rcases test with ⟨digit,nv⟩|⟨⟨h,hi⟩,nd⟩
        · exact (typed (rd.digitMap H hw digit ⟨f,df,md⟩) nv).1
        exact shape.2.1 h hi n nd
      obtain ⟨l,pos⟩ := bank.position H hw num ia mw nw
      obtain ⟨k,kw,lk⟩ := hw.1.2 l (pos.extent bank).1
      refine ⟨k,kw,?_⟩
      intro x y hx hy near
      rw [obs.coordinate jw co hx,obs.coordinate jw co hy]
      have rx := (chart.space x).mp hx
      have ry := (chart.space y).mp hy
      obtain ⟨r,g,xg,mr⟩ := rx.cellAt ia mw
      obtain ⟨s,h,yh,ms⟩ := ry.cellAt ia mw
      have eq := near l i m n r s (succMem lk) pos ⟨g,xg,mr⟩ ⟨h,yh,ms⟩
      rcases test with ⟨digit,_⟩|⟨⟨t,ti⟩,_⟩
      · rw [rawTestDigit rx xg (rx.roster xg) mr digit,rawTestDigit ry yh (ry.roster yh) ms digit]
        rcases digit with zi|li
        · have gr := (typed (rx.roster xg) mr).2.1 zi
          have gs := (typed (ry.roster yh) ms).2.1 zi
          obtain ⟨u,nu⟩ := total gr nw
          obtain ⟨b,nb⟩ := total gs nw
          have same := (baseVacancy zi gr nu).symm.trans (eq.1.trans (baseVacancy zi gs nb))
          cases bitDetermined H (typed gr nu).2 (typed gs nb).2 same
          exact ⟨fun nv => unique gr nu nv ▸ nb,fun nv => unique gs nb nv ▸ nu⟩
        exact eq.2 li v
      rw [rawTestBit rx xg mr ti,rawTestBit ry yh ms ti]
      exact (succBit ti r n).symm.trans (eq.1.trans (succBit ti s n))
    exact ⟨j,jw,fun _ _ hx hy _ => iff_of_true ⟨_,ju,hx⟩ ⟨_,ju,hy⟩⟩
  exact ⟨j,jw,fun x y hx hy _ => iff_of_false (fun r => hit ⟨x,hx,r⟩) (fun r => hit ⟨y,hy,r⟩)⟩

#print axioms RawObservations.singleControlled

end IU4102.Native

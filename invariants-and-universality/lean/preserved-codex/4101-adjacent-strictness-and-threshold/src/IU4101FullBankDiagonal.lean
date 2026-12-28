import IU4101NonemptyDiagonal
import IU4101InternalGroundHierarchy
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4101InternalDiagonal
open IU4102 IU4103 IU4103.Form IU4102.Native IU4101InternalCollapse
universe u
variable {V : Type u} [Membership V V]

theorem two_power_points (H : ZF V) {A C : V} (live : ¬ void A)
    (pow : PowerCarrier A C) : Distinct C := by
  obtain ⟨E,hE⟩ := sep H A (fun _ => False) .bot (fun _ => A) (by intros; exact Iff.rfl)
  have z : void E := fun k h => ((hE k).mp h).2
  exact ⟨E,A,(pow E).mpr (fun _ e => (z _ e).elim),(pow A).mpr (fun _ e => e),
    fun e => live (e ▸ z)⟩

/-- Insert an arbitrary ground value at one varying-rank ladder coordinate. -/
theorem ground_coordinate (H : ZF V) {w a L i R D x n j B y : V}
    (lad : ladder w a L) (ld : LadderDomainSet L i D)
    (point : GroundProductPoint L i R D x)
    (rung : rel L i n j) (bank : val R j B) (yb : y ∈ B) :
    ∃ z, GroundProductPoint L i R D z ∧ val z n y ∧
      ∀ m v, m ≠ n → (val z m v ↔ val x m v) := by
  let step (m v : V) := (m = n ∧ v = y) ∨ (m ≠ n ∧ val x m v)
  obtain ⟨z,graphZ,read⟩ := makeGraph (A := el D) (B := fun _ => True) H
    ⟨D,fun _ => Iff.rfl⟩ step
    (ex (both (pairF 1 2 0) (alt (both (.eq 2 3) (.eq 0 4))
       (both (.imp (.eq 2 3) .bot) (valF 5 2 0)))))
    (push n (push y fun _ => x))
    (by intros; simp only [step,exS,andS,orS,pairS,valS,sat,push,Ne])
    (fun _ _ _ _ => trivial) (by
      intro m md
      by_cases mn : m = n
      · exact ⟨y,fun v => ⟨fun e => e.elim And.right (fun h => (h.1 mn).elim),
          fun vy => .inl ⟨mn,vy⟩⟩⟩
      obtain ⟨t,mt⟩ := total point.1 md
      exact ⟨t,fun v => ⟨fun e => e.elim (fun h => (mn h.1).elim)
        (fun h => unique point.1 h.2 mt),fun vt => .inr ⟨mn,vt.symm ▸ mt⟩⟩⟩)
  refine ⟨z,⟨graphZ,?_⟩,(read n y).mpr ⟨(ld n).mpr ⟨j,rung⟩,.inl ⟨rfl,rfl⟩⟩,?_⟩
  · intro m k v mk mv
    rcases ((read m v).mp mv).2 with ⟨rfl,rfl⟩|⟨_,xv⟩
    · exact ⟨B,(ladderRankUnique lad rung mk) ▸ bank,yb⟩
    · exact point.2 m k v mk xv
  · intro m v mn
    exact (read m v).trans ⟨fun h => h.2.elim (fun h => (mn h.1).elim) And.right,
      fun xv => ⟨(typed point.1 xv).1,.inr ⟨mn,xv⟩⟩⟩

/-- The induction is by the least member of an internal bad set. -/
theorem all_ground_banks_distinct (H : ZF V) (ac : IU4101.ChoiceInside V)
    {w a L G : V} (hw : omega w) (ha : ord a) (lad : ladder w a L)
    (gg : fam G (el a))
    (steps : ∀ i C : V, val G i C → ∃ R, past G i R ∧ GroundHierarchyStep w L i R C) :
    ∀ i C : V, val G i C → Distinct C := by
  have inhabited := ground_hierarchy_nonempty H ac hw ha lad gg steps
  obtain ⟨Bad,bad⟩ := sep H a (fun i => ∃ C : V, val G i C ∧ ¬ Distinct C)
    (ex (both (valF 2 1 0) (.imp (distinctF 0) .bot))) (fun _ => G)
    (by intros; simp only [exS,andS,valS,distinctS,sat,push])
  intro i C ic
  apply Classical.byContradiction
  intro no
  obtain ⟨k,hk,min⟩ := H.2.1 Bad (fun emp =>
    emp i ((bad i).mpr ⟨(typed gg ic).1,C,ic,no⟩))
  obtain ⟨ka,A,kA,fail⟩ := (bad k).mp hk
  obtain ⟨R,pr,h⟩ := steps k A kA
  apply fail
  rcases h with ⟨_,pow⟩|⟨j,B,_,jb,pow⟩|⟨limk,D,ld,pow⟩
  · obtain ⟨z,zw,_⟩ := hw.1.1
    exact two_power_points H (fun hx => hx z zw) pow
  · exact two_power_points H (inhabited j B ((valPast pr).mp jb).2) pow
  have slot : ∃ n j : V, rel L k n j := by
    obtain ⟨f,kf⟩ := total lad.1 (show le k a ∧ lim k from ⟨.inl ka,limk⟩)
    rcases lad.2 k f kf with g|g
    · obtain ⟨n,nk⟩ := Classical.byContradiction
        (fun t : ¬ ∃ n : V, n ∈ k => limk.1 (fun n h => t ⟨n,h⟩))
      exact ⟨n,n,f,kf,g.2 n nk⟩
    · obtain ⟨n,nw,_⟩ := hw.1.1
      obtain ⟨j,nj⟩ := total g.1 nw
      exact ⟨n,j,f,kf,nj⟩
  obtain ⟨n,j,nj⟩ := slot
  have jk := ladderRankBelow lad nj
  have ja := ha.1 k ka j jk
  obtain ⟨B,jb⟩ := total gg ja
  have twoB : Distinct B := Classical.byContradiction
    (fun e => min j jk ((bad j).mpr ⟨ja,B,jb,e⟩))
  obtain ⟨u,v,ub,vb,ne⟩ := twoB
  have jB := (valPast pr).mpr ⟨jk,jb⟩
  obtain ⟨t,ta⟩ := Classical.byContradiction
    (fun e : ¬ ∃ t : V, t ∈ A => inhabited k A kA (fun t h => e ⟨t,h⟩))
  have pt := (pow t).mp ta
  obtain ⟨x,px,xu,_⟩ := ground_coordinate H lad ld pt nj jB ub
  obtain ⟨y,py,yv,_⟩ := ground_coordinate H lad ld pt nj jB vb
  exact ⟨x,y,(pow x).mpr px,(pow y).mpr py,fun e => ne (unique py.1 (e ▸ xu) yv)⟩

#print axioms ground_coordinate
#print axioms all_ground_banks_distinct
end IU4101InternalDiagonal

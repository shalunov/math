import IU8101ClosedFactors

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

variable {D Y I J : M.obj} {P : M.obj → Prop}

def Within (M : Model.{u}) (I U x : M.obj) :=
  ∀ i : N M, M.mem i.v I → M.mem (read M x i.v) (read M U i.v)

theorem withinD (I U : M.obj) {x : Γ → M.obj} (v : V A x) :
    IU823FO.D A (fun a => Within M I U (x a)) := by
  unfold Within
  fd

structure Restriction (M : Model.{u}) (X Dm C R U Y D : M.obj) : Prop where
  original : Codes M X Dm C R
  rows : OpenRows M X Dm U
  codes : Codes M Y Dm D R
  lower : ∀ i : N M, M.sub (read M U i.v) (read M Y i.v)
  upper : ∀ i : N M, M.sub (read M Y i.v) (read M X i.v)
  dense : ∀ i j : N M, M.mem (read M (read M D i.v) j.v) (read M U i.v)

theorem restrict_open (p : Codes M X Dm C R) (u : OpenRows M X Dm U) :
    ∃ Y D, Restriction M X Dm C R U Y D := by
  let f := fun j => closure M (read M X j) (read M Dm j) (read M U j)
  let g := fun j => insideRow M (read M C j) (read M U j)
  let Y := tab M M.omega f
  let D := tab M M.omega g
  let a := V.root M
  have k : V (base M) f := closureV ((V.const X).rd a) ((V.const Dm).rd a) ((V.const U).rd a)
  have l : V (base M) g := insideV ((V.const C).rd a) ((V.const U).rd a)
  obtain ⟨h,s⟩ := tab_spec M.omega k
  obtain ⟨b,t⟩ := tab_spec M.omega l
  refine ⟨Y,D,p,u,⟨h,p.2.1,b,p.2.2.2.1,?_⟩,?_,?_,?_⟩
  · intro j hj
    unfold Y D
    rw [s j hj,t j hj]
    obtain ⟨v,w,e⟩ := u.2 ⟨j,hj⟩
    exact restricted (p.atCoord ⟨j,hj⟩) v w e
  · intro i
    unfold Y
    rw [s _ i.ok]
    exact contained (p.atCoord i) (u.2 i).1
  · intro i
    unfold Y
    rw [s _ i.ok]
    exact fun _ z => ((mem_closure _ _ _ _).mp z).1
  intro i j
  unfold D
  rw [t _ i.ok]
  obtain ⟨v,w,e⟩ := u.2 i
  exact row_in (p.atCoord i) v w e j

namespace Restriction
variable (r : Restriction M X Dm C R U Y D)
include r

theorem larger (a : M.sub I M.omega) : M.sub (Part M Y I) (Part M X I) := by
  intro z hz
  obtain ⟨k,v⟩ := (mem_part _ _ _ _).mp hz
  exact (mem_part _ _ _ _).mpr ⟨k,fun j h => r.upper ⟨j,a _ h⟩ _ (v _ h)⟩
theorem smaller (a : M.sub I M.omega) (hx : M.mem x (Part M X I)) (h : Within M I U x) :
    M.mem x (Part M Y I) :=
  (mem_part _ _ _ _).mpr ⟨((mem_part _ _ _ _).mp hx).1,fun j v =>
    r.lower ⟨j,a _ v⟩ _ (h ⟨j,a _ v⟩ v)⟩
theorem centers (I : M.obj) (b : N M) : Within M I U ((space M Y Dm D I).center b) := by
  intro i hi
  rw [((space M Y Dm D I).center_spec b).2 i hi]
  exact r.dense i _

theorem within_open (a : M.sub I (initial M n.v)) :
    (space M X Dm C I).Open (Within M I U) := by
  let B := space M X Dm C I
  have p : B.Valid := ⟨fun j h => prefix_sub n _ (a _ h),R,r.original⟩
  intro x hx h
  let L := fun j : N M => ∃ m : N M, ∀ z, M.mem z B.Y → B.Near m x z →
    ∀ i : N M, M.mem i.v I → i < j → M.mem (read M z i.v) (read M U i.v)
  have e (j) : L j := by
    apply IU823FO.D.ind (r:=L) _ _ _ j
    · unfold L Near Close Sets.atPair
      fd
    · exact ⟨0,fun _ _ _ i _ l => (lt0 i l).elim⟩
    intro i ih
    obtain ⟨m,t⟩ := ih
    by_cases v : M.mem i.v I
    · have d := (r.original.atCoord i).dist
      obtain ⟨k,w⟩ := (r.rows.2 i).2.1 _ (coord hx v) (h i v)
      let g := plus m (plus (S i) k)
      refine ⟨g,fun z hz l j hj s => ?_⟩
      rcases ltS.mp s with rfl|s
      · exact w _ (coord hz hj) (d.antitone (coord hx hj) (coord hz hj)
          (ll (leQ _ _) (leQ _ _)) (l j hj (Sle.mp (ll (leP _ _) (leQ _ _)))))
      exact t _ hz (p.mono hx hz (leP _ _) l) j hj s
    refine ⟨m,fun z hz l j hj s => ?_⟩
    rcases ltS.mp s with rfl|s
    · exact (v hj).elim
    exact t _ hz l j hj s
  obtain ⟨m,t⟩ := e n
  exact ⟨m,fun z hz l i hi => t z hz l i hi ((mem_prefix _ _ _).mp (a _ hi)).2⟩
end Restriction
end Category
end IU8101.FO

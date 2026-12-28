import IU4101SyncPaths
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4102.Native
universe u
variable {V : Type u} [Membership V V]

/-- U labels the physical words. Each digit of a new numerical
    path uses the independent stream F at its own rung. -/
def SyncRow (w L F U i R : V) : Prop :=
  ∃ f, val U i f ∧ ((void i ∧ BaseVirtual w f R) ∨
    (∃ j g, succ j i ∧ val U j g ∧ MaskVirtual w f g R) ∨
    (lim i ∧ RungRoster w L F i f R))

def syncRowF (w L F U i R : Nat) : IU4102.F :=
  ex (both (valF (U+1) (i+1) 0)
    (alt (both (voidF (i+1)) (baseVirtualF (w+1) 0 (R+1)))
      (alt (ex (ex (both (succF 1 (i+3)) (both (valF (U+3) 1 0)
        (maskVirtualF (w+3) 2 0 (R+3))))))
      (both (limF (i+1)) (rungRosterF (w+1) (L+1) (F+1) (i+1) 0 (R+1))))))

theorem syncRowS (s : Nat → V) (w L F U i R : Nat) :
    sat (syncRowF w L F U i R) s ↔
      SyncRow (s w) (s L) (s F) (s U) (s i) (s R) := by
  simp only [syncRowF,SyncRow,exS,andS,orS,valS,voidS,baseVirtualS,
    succS,maskVirtualS,limS,rungRosterS,push]

theorem sync_row_unique (H : ZF V) {w L I F U i R S : V}
    (ug : fam U (el I))
    (r : SyncRow w L F U i R) (s : SyncRow w L F U i S) : R = S := by
  obtain ⟨f,uf,t⟩ := r
  obtain ⟨f',uf',t'⟩ := s
  have e := unique ug uf' uf
  subst f'
  rcases t with ⟨z,b⟩|⟨j,g,sj,jg,b⟩|⟨l,b⟩ <;>
    rcases t' with ⟨z',c⟩|⟨k,h,sk,kh,c⟩|⟨l',c⟩
  · exact graphValUnique H b.1 c.1 (fun n x => (b.2 n x).trans (c.2 n x).symm)
  · exact (z k (succMem sk)).elim
  · exact (l'.1 z).elim
  · exact (z' j (succMem sj)).elim
  · have e := predEq H sk sj
    subst k
    have e := unique ug kh jg
    subst h
    exact graphValUnique H b.1 c.1 (fun n x => (b.2 n x).trans (c.2 n x).symm)
  · exact (l'.2 ⟨j,sj⟩).elim
  · exact (l.1 z').elim
  · exact (l.2 ⟨k,sk⟩).elim
  · exact graphValUnique H b.1 c.1 (fun n x => (b.2 n x).trans (c.2 n x).symm)

structure SyncInput (w I L F U : V) : Prop where
  f : fam F (el I)
  u : fam U (el I)
  typed : ∀ i f, val U i f → ∃ K, maps f w K ∧ (void i → ∀ x, x ∈ K → sub x w)
  paths : ∀ i f k b, val U i f → lim i → val f k b → fam b (el w)
  seen : ∀ i f k b n x, val U i f → lim i → val f k b → val b n x →
    ∃ j g t, rel L i n j ∧ val F j g ∧ t ∈ w ∧ val g t x

theorem sync_raw (H : ZF V) {w a I L F U : V} (hw : omega w)
    (ordI : ord I) (lad : ladder w a L) (data : SyncInput w I L F U) :
    ∃ D, RawAddressData w I D ∧
      ∀ i R, val D i R ↔ i ∈ I ∧ SyncRow w L F U i R := by
  classical
  have produce (i : V) (ii : i ∈ I) : ∃ R, SyncRow w L F U i R := by
    obtain ⟨f,uf⟩ := total data.u ii
    obtain ⟨K,fm,base⟩ := data.typed i f uf
    by_cases z : void i
    · obtain ⟨R,rr,rv⟩ := base_virtual_roster H hw fm (base z)
      exact ⟨R,f,uf,.inl ⟨z,rr,rv⟩⟩
    by_cases sc : ∃ j, succ j i
    · obtain ⟨j,sj⟩ := sc
      obtain ⟨g,jg⟩ := total data.u (ordI.1 i ii j (succMem sj))
      obtain ⟨R,rr,rv⟩ := mask_roster (g := g) H fm
      exact ⟨R,f,uf,.inr (.inl ⟨j,g,sj,jg,rr,rv⟩)⟩
    have li : lim i := ⟨z,sc⟩
    obtain ⟨R,rr⟩ := rung_roster H hw lad data.f fm
      (fun k b => data.paths i f k b uf li)
      (fun k b n x => data.seen i f k b n x uf li)
    exact ⟨R,f,uf,.inr (.inr ⟨li,rr⟩)⟩
  obtain ⟨D,dg,dr⟩ := makeGraph (A := el I) (B := fun _ => True) H
    ⟨I,fun _ => Iff.rfl⟩ (SyncRow w L F U)
    (ex (both (pairF 1 2 0) (syncRowF 3 4 5 6 2 0)))
    (push w (push L (push F fun _ => U)))
    (by intros; simp only [exS,andS,pairS,syncRowS,push])
    (fun _ _ _ _ => trivial) (by
      intro i ii
      obtain ⟨R,rs⟩ := produce i ii
      exact ⟨R,fun S => ⟨fun ss => sync_row_unique H data.u ss rs,fun e => e.symm ▸ rs⟩⟩)
  refine ⟨D,⟨dg,?_,?_,?_⟩,dr⟩
  · intro i f df z
    rcases ((dr i f).mp df).2 with ⟨_,_,⟨_,b⟩|⟨j,_,sj,_,_⟩|⟨li,_⟩⟩
    · exact b.1
    · exact (z j (succMem sj)).elim
    · exact (li.1 z).elim
  · intro i j f df sj
    rcases ((dr i f).mp df).2 with ⟨_,_,⟨z,_⟩|⟨_,_,_,_,b⟩|⟨li,_⟩⟩
    · exact (z j (succMem sj)).elim
    · exact b.1
    · exact (li.2 ⟨j,sj⟩).elim
  · intro i f df li
    rcases ((dr i f).mp df).2 with ⟨_,_,⟨z,_⟩|⟨j,_,sj,_,_⟩|⟨_,b⟩⟩
    · exact (li.1 z).elim
    · exact (li.2 ⟨j,sj⟩).elim
    · exact b.1

end IU4101InternalCollapse

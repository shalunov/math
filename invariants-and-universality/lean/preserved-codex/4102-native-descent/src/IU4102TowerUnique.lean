import IU4102Occupied
import IU4101Rows
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem familyRowsUnique (H : ZF V) {A : V → Prop} {C D : V}
    (c : fam C A) (d : fam D A)
    (e : ∀ i, A i → ∀ x, row C i x ↔ row D i x) : C = D := by
  apply graphValUnique H c d
  intro i x
  have forced (u v : V) (cu : val C i u) (dv : val D i v) : u = v := by
    exact ext H fun y => (recordedRow c cu y).symm.trans
      ((e i (typed c cu).1 y).trans (recordedRow d dv y))
  constructor
  · intro h
    obtain ⟨y,iy⟩ := total d (typed c h).1
    exact (forced x y h iy).symm ▸ iy
  · intro h
    obtain ⟨y,iy⟩ := total c (typed d h).1
    exact (forced y x iy h) ▸ iy

/-- Any two solutions of the original internal tower equations really
are the same sets. Reuses the checked initial-map comparison at the
identity, without rebuilding its pure-membership induction. -/
theorem towerUnique (H : ZF V) {w a L C E Q D F R : V} (ha : ord a)
    (lad : ladder w a L) (t : tower w a L C E Q) (t' : tower w a L D F R) :
    C = D ∧ E = F ∧ Q = R := by
  have J : Initial (id : V → V) :=
    ⟨fun _ _ h => h,fun _ z => ⟨fun h => ⟨z,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩⟩
  have cp : C = D :=
    familyRowsUnique H t.1 t'.1 (fun _ ia x =>
      ⟨(towerAbsolute H H J t t' lad ha ia).1 x,(towerAbsolute H H J t' t lad ha ia).1 x⟩)
  subst D
  have ep : E = F := by
    apply familyRowsUnique H t.2.1 t'.2.1
    intro i ia p
    have e := (towerAbsolute H H J t t' lad ha ia).2
    constructor
    · intro hp
      obtain ⟨u,v,hu,hv,hp',_⟩ := ((t.2.2.2 i ia).2.1 p).mp hp
      obtain ⟨r,ri,pr⟩ := hp
      obtain ⟨s,si,q,hq,pq⟩ := (e u v hu hv).mpr ⟨r,ri,p,pr,hp'⟩
      exact ⟨s,si,(pairEq H pq hp') ▸ hq⟩
    · intro hp
      obtain ⟨u,v,hu,hv,hp',_⟩ := ((t'.2.2.2 i ia).2.1 p).mp hp
      obtain ⟨r,ri,pr⟩ := hp
      obtain ⟨s,si,q,hq,pq⟩ := (e u v hu hv).mp ⟨r,ri,p,pr,hp'⟩
      exact ⟨s,si,(pairEq H pq hp') ▸ hq⟩
  subst F
  exact ⟨rfl,rfl,familyRowsUnique H t.2.2.1 t'.2.2.1 fun i ia x =>
    ((t.2.2.2 i ia).2.2 x).trans ((t'.2.2.2 i ia).2.2 x).symm⟩

theorem existsUniqueTower (H : ZF V) {w a L : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) :
    ∃ C E Q, tower w a L C E Q ∧
      ∀ C' E' Q', tower w a L C' E' Q' ↔ C' = C ∧ E' = E ∧ Q' = Q := by
  obtain ⟨C,E,Q,t⟩ := towerExists H hw ha lad
  refine ⟨C,E,Q,t,fun C' E' Q' => ⟨fun h => towerUnique H ha lad h t,?_⟩⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact t

end IU4102.Native

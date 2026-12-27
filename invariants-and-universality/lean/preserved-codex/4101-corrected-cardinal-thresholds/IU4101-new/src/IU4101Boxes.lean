import IU4101Profiles
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

/-- A history is a finite conjunction of signed coordinate tests.
The sign is positive at zero, negative at any other value. This
includes absence of a successor edge, not just its presence. -/
def Pass (B J z o h x : V) := ∀ k d i s, val h k d → At J z o i s d →
  (row B i x ↔ s = z)
def Box (B J z o I j x : V) := ∀ h, val I h j → Pass B J z o h x

def passF (B J z o h x : Nat) : F :=
  .all <| .all <| .all <| .all <| .imp (valF (h+4) 3 2) <|
    .imp (atF (J+4) (z+4) (o+4) 1 0 2) (iffF (rowF (B+4) 1 (x+4)) (.eq 0 (z+4)))
def boxF (B J z o I j x : Nat) : F :=
  .all (.imp (valF (I+1) 0 (j+1)) (passF (B+1) (J+1) (z+1) (o+1) 0 (x+1)))
theorem passS (s : Nat → V) (B J z o h x : Nat) :
    sat (passF B J z o h x) s ↔ Pass (s B) (s J) (s z) (s o) (s h) (s x) := by
  simp only [passF,Pass,sat,valS,atS,iffS,rowS,push]
theorem boxS (s : Nat → V) (B J z o I j x : Nat) :
    sat (boxF B J z o I j x) s ↔ Box (s B) (s J) (s z) (s o) (s I) (s j) (s x) := by
  simp only [boxF,Box,sat,valS,passS,push]

def Boxes (w X B J z o I U : V) := Basic w X U ∧
  ∀ j x, j ∈ w → x ∈ X → (row U j x ↔ Box B J z o I j x)

theorem allBoxes (H : ZF V) {w X B J z o I : V}
    (g : Grid w J z o) (b : Basic w X B) (ix : graph I (history w) (el w)) (ii : inj I) :
    ∃ U, Boxes w X B J z o I U ∧ ∀ h, history w h → ∃ j, j ∈ w ∧
      ∀ x, row U j x ↔ x ∈ X ∧ Pass B J z o h x := by
  let test := fun j W : V => ∀ x, x ∈ W ↔ x ∈ X ∧ Box B J z o I j x
  obtain ⟨U,m,e⟩ := makeGraph (A := el w) (B := fun W => sub W X)
    H ⟨w,fun _ => Iff.rfl⟩ test
    (ex (both (pairF 1 2 0) (.all (iffF (.mem 0 1)
      (both (.mem 0 4) (boxF 5 6 7 8 9 3 0))))))
    (push X (push B (push J (push z (push o fun _ => I)))))
    (by intros; simp only [test,exS,andS,pairS,iffS,sat,boxS,push])
    (fun _ _ _ r x l => ((r x).mp l).1) (by
      intro j _
      obtain ⟨W,k⟩ := sep H X (Box B J z o I j) (boxF 1 2 3 4 5 6 0)
        (push B (push J (push z (push o (push I fun _ => j)))))
        (by intro; simp only [boxS,push])
      exact ⟨W,fun T => ⟨fun r => ext H fun v => (r v).trans (k v).symm,
        fun r => r.symm ▸ (show test j W from k)⟩⟩)
  have eq (j x : V) (jw : j ∈ w) : row U j x ↔ x ∈ X ∧ Box B J z o I j x := by
    constructor
    · rintro ⟨W,h,v⟩
      exact (((e _ _).mp h).2 x).mp v
    · intro h
      obtain ⟨W,v⟩ := total m jw
      exact ⟨W,v,(((e _ _).mp v).2 x).mpr h⟩
  have all (h : V) (hh : history w h) :
      ∃ j, j ∈ w ∧ ∀ x, row U j x ↔ x ∈ X ∧ Pass B J z o h x := by
    obtain ⟨j,v⟩ := total ix hh
    have jw := (typed ix v).2
    exact ⟨j,jw,fun x => (eq j x jw).trans (and_congr_right fun _ =>
      ⟨fun l => l h v,fun l r rj => (ii h r j v rj) ▸ l⟩)⟩
  refine ⟨U,⟨⟨m,?_,?_⟩,fun j x jw hx => (eq j x jw).trans (and_iff_right hx)⟩,all⟩
  · intro x hx
    have nil : maps z z w := ⟨fun p l => (g.zero p l).elim,fun p l => (g.zero p l).elim⟩
    obtain ⟨j,jw,h⟩ := all z ⟨z,g.zw,nil⟩
    exact ⟨j,jw,(h x).mpr ⟨hx,fun _ _ _ _ v => (g.zero _ (typed nil v).1).elim⟩⟩
  · intro x y hx hy same
    apply b.2.2 x y hx hy
    intro i iw
    obtain ⟨d,t⟩ := g.index H iw g.zw
    obtain ⟨h,mh,eh⟩ := constantGraph (A := el o) (B := el w) H ⟨o,fun _ => Iff.rfl⟩
      (c := d) (g.typedAt t).2.2
    obtain ⟨j,jw,p⟩ := all h ⟨o,g.ow,mh⟩
    have single (v : V) (vx : v ∈ X) : row U j v ↔ row B i v := by
      refine (p v).trans ⟨fun a => (a.2 z d i z
        ((eh z d).mpr ⟨(g.one z).mpr (.inr rfl),rfl⟩) t).mpr rfl,fun a => ⟨vx,?_⟩⟩
      intro r d' i' s rv u
      have de := ((eh r d').mp rv).2
      subst d'
      obtain ⟨rfl,rfl⟩ := g.components u t
      exact iff_of_true a rfl
    exact (single x hx).symm.trans ((same j jw).trans (single y hy))

/-- One fixed code for the raw coordinate chart, plus its finite tests.
None of these parameters encodes an arbitrary family of kernels. -/
structure RawOpen (w a X B U J z o I : V) : Prop where
  data : ∀ D, D ∈ X ↔ RawAddressData w a D
  grid : Grid w J z o
  index : graph I (history w) (el w)
  injective : inj I
  tests : Basic w X B
  boxes : Boxes w X B J z o I U
  full : ∀ h, history w h → ∃ j, j ∈ w ∧
    ∀ x, row U j x ↔ x ∈ X ∧ Pass B J z o h x

theorem makeOpen (H : ZF V) {w a L C E Q X B R : V}
    (hw : omega w) (ad : AD w) (D : Raw w a L C E Q X B R) :
    ∃ U J z o I, RawOpen w a X B U J z o I := by
  obtain ⟨J,z,o,g⟩ := gridExists H hw ad
  obtain ⟨I,ix,ii⟩ := historyIndex H hw ad
  obtain ⟨U,m,e⟩ := allBoxes H g D.basis ix ii
  exact ⟨U,J,z,o,I,D.raw,g,ix,ii,D.basis,m,e⟩
end IU4101.Charts

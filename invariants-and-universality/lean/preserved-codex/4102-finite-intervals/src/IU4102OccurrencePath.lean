import IU4102UniformPlacement
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- A digit is selected using literal occurrence in the alphabet at the
rung. The rank tag is read from the very same ladder used by the tower. -/
def ChildDigit (L F' i x n k : V) : Prop :=
  ∃ r f y, rel L i n r ∧ val F' r f ∧ val x n y ∧ val f k y

def childDigitF (L T i x n k : Nat) : F :=
  ex <| ex <| ex <| both (relF (L+3) (i+3) (n+3) 2) <|
    both (valF (T+3) 2 1) <| both (valF (x+3) (n+3) 0) (valF 1 (k+3) 0)

theorem childDigitS (s : Nat → V) (L T i x n k : Nat) :
    sat (childDigitF L T i x n k) s ↔ ChildDigit (s L) (s T) (s i) (s x) (s n) (s k) := by
  simp only [childDigitF,ChildDigit,exS,andS,relS,valS,push]

def ReadDigit (w L F' z i x n k : V) : Prop :=
  firstOn w (ChildDigit L F' i x n) k ∨
    (k = z ∧ ¬ ∃ j, j ∈ w ∧ ChildDigit L F' i x n j)

def readDigitF (w L T z i x n k : Nat) : F :=
  alt (both (.mem k w) (both (childDigitF L T i x n k) (.all (.imp (.mem 0 (k+1))
    (.imp (childDigitF (L+1) (T+1) (i+1) (x+1) (n+1) 0) .bot)))))
    (both (.eq k z) (.imp (ex (both (.mem 0 (w+1))
      (childDigitF (L+1) (T+1) (i+1) (x+1) (n+1) 0))) .bot))

theorem readDigitS (s : Nat → V) (w L T z i x n k : Nat) :
    sat (readDigitF w L T z i x n k) s ↔
      ReadDigit (s w) (s L) (s T) (s z) (s i) (s x) (s n) (s k) := by
  simp only [readDigitF,ReadDigit,firstOn,orS,andS,sat,childDigitS,exS,push,Not]

def DigitPath (w L F' z i x p : V) : Prop :=
  maps p w w ∧ ∀ n k, val p n k ↔ n ∈ w ∧ ReadDigit w L F' z i x n k

def digitPathF (w L T z i x p : Nat) : F :=
  both (mapsF p w w) <| .all <| .all <| iffF (valF (p+2) 1 0)
    (both (.mem 1 (w+2)) (readDigitF (w+2) (L+2) (T+2) (z+2) (i+2) (x+2) 1 0))

theorem digitPathS (s : Nat → V) (w L T z i x p : Nat) :
    sat (digitPathF w L T z i x p) s ↔ DigitPath (s w) (s L) (s T) (s z) (s i) (s x) (s p) := by
  simp only [digitPathF,DigitPath,andS,mapsS,sat,iffS,valS,readDigitS,push]

theorem digitPathExists (H : ZF V) {w z : V} (hw : omega w) (zw : z ∈ w) (L T i x : V) :
    ∃ p, ∀ q, DigitPath w L T z i x q ↔ q = p := by
  obtain ⟨p,g,e⟩ := makeGraph (A := el w) (B := el w) H ⟨w,fun _ => Iff.rfl⟩
    (ReadDigit w L T z i x)
    (ex (both (pairF 1 2 0) (readDigitF 3 4 5 6 7 8 2 0)))
    (push w (push L (push T (push z (push i fun _ => x)))))
    (by intros; simp only [exS,andS,pairS,readDigitS,push])
    (by rintro _ _ _ (q|⟨rfl,_⟩); exact q.1; exact zw) (by
      intro n _
      by_cases h : ∃ j, j ∈ w ∧ ChildDigit L T i x n j
      · obtain ⟨j,fj⟩ := firstExists H (omegaOrd H hw) (ChildDigit L T i x n)
          (childDigitF 1 2 3 4 5 0) (push L (push T (push i (push x fun _ => n))))
          (by intro; simp only [childDigitS,push]) h
        exact ⟨j,fun k => ⟨fun t => t.elim (fun fk => firstUnique H (omegaOrd H hw) fk fj)
          (fun bad => (bad.2 h).elim),fun e => .inl (e.symm ▸ fj)⟩⟩
      · exact ⟨z,fun k => ⟨fun t => t.elim (fun fk => (h ⟨k,fk.1,fk.2.1⟩).elim)
          And.left,fun e => .inr ⟨e,h⟩⟩⟩)
  exact ⟨p,fun q => ⟨fun hq => graphValUnique H hq.1 g fun n k =>
    (hq.2 n k).trans (e n k).symm,fun hq => hq.symm ▸ (show DigitPath w L T z i x p from ⟨g,e⟩)⟩⟩

def DigitRow (w L T z i R : V) : Prop :=
  fam R (el w) ∧ ∀ k p, val R k p ↔ k ∈ w ∧ ∃ f x, val T i f ∧ val f k x ∧ DigitPath w L T z i x p

def digitRowF (w L T z i R : Nat) : F :=
  both (rankFamF w R) <| .all <| .all <| iffF (valF (R+2) 1 0) <|
    both (.mem 1 (w+2)) <| ex <| ex <| both (valF (T+4) (i+4) 1) <|
      both (valF 1 3 0) (digitPathF (w+4) (L+4) (T+4) (z+4) (i+4) 0 2)

theorem digitRowS (s : Nat → V) (w L T z i R : Nat) :
    sat (digitRowF w L T z i R) s ↔ DigitRow (s w) (s L) (s T) (s z) (s i) (s R) := by
  simp only [digitRowF,DigitRow,andS,rankFamS,sat,iffS,valS,exS,digitPathS,push]

theorem digitRowExists (H : ZF V) {w L T z a C i : V}
    (hw : omega w) (zw : z ∈ w) (gt : fam T (el a))
    (types : ∀ i f, val T i f → RankedRoster w C i f) (ia : i ∈ a) :
    ∃ R, ∀ S, DigitRow w L T z i S ↔ S = R := by
  obtain ⟨f,tf⟩ := total gt ia
  have gf := types i f tf
  obtain ⟨R,g,e⟩ := makeGraph (A := el w) (B := fun _ => True) H ⟨w,fun _ => Iff.rfl⟩
    (fun k p => ∃ f x, val T i f ∧ val f k x ∧ DigitPath w L T z i x p)
    (ex <| both (pairF 1 2 0) <| ex <| ex <| both (valF 7 9 1) <|
      both (valF 1 4 0) (digitPathF 5 6 7 8 9 0 2))
    (push w (push L (push T (push z fun _ => i))))
    (by intros; simp only [exS,andS,pairS,valS,digitPathS,push])
    (fun _ _ _ _ => trivial) (by
      intro k kw
      obtain ⟨x,kx⟩ := total gf kw
      obtain ⟨p,ep⟩ := digitPathExists H hw zw L T i x
      refine ⟨p,fun q => ⟨?_,fun eq => ⟨f,x,tf,kx,(ep q).mpr eq⟩⟩⟩
      rintro ⟨f',x',tf',kx',path⟩
      have ef := unique gt tf' tf
      subst f'
      exact (ep q).mp ((unique gf kx' kx) ▸ path))
  exact ⟨R,fun S => ⟨fun h => graphValUnique H h.1 g fun k p =>
    (h.2 k p).trans (e k p).symm,fun h => h.symm ▸ (show DigitRow w L T z i R from ⟨g,e⟩)⟩⟩

end IU4102.Native

import S4104Joint
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace IU4104.Successive
open IU4102 IU4103 IU4103.Form IU4101 IU4102.Native
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ K P j m z o : V}

/- Reals are internal functions into {0,1}. An index for a finite
change is the fixed history index of an internal mask. Unused indices
act as the identity. A bound may be any member of the model's omega. -/
def RealTape (w x : V) := graph x (el w) Bits
def Different (x y i : V) := ∃ b c, val x i b ∧ val y i c ∧ b ≠ c
def Ezero (w x y : V) :=
  ∃ k, k ∈ w ∧ ∀ i, i ∈ w → i ∉ k → ∀ b, val x i b ↔ val y i b
def Orbit (w : V) := cls (RealTape w) (Ezero w)
def Mask (J o n i : V) := ∃ h, val J h n ∧ val h i o
def Masks (w J o : V) :=
  (∀ n, n ∈ w → ∃ k, k ∈ w ∧ ∀ i, Mask J o n i → i ∈ k) ∧
  ∀ k, k ∈ w → ∀ A, sub A k → ∃ n, n ∈ w ∧ ∀ i, Mask J o n i ↔ i ∈ A

def differentF (x y i : Nat) : F :=
  ex (ex (both (valF (x+2) (i+2) 1)
    (both (valF (y+2) (i+2) 0) (.imp (.eq 1 0) .bot))))
def eZeroF (w x y : Nat) : F :=
  ex (both (.mem 0 (w+1)) (.all (.imp (.mem 0 (w+2))
    (.imp (.imp (.mem 0 1) .bot)
      (.all (iffF (valF (x+3) 1 0) (valF (y+3) 1 0)))))))
def maskF (J o n i : Nat) : F :=
  ex (both (valF (J+1) 0 (n+1)) (valF 0 (i+1) (o+1)))
theorem differentS (s : Nat → V) (x y i : Nat) :
    sat (differentF x y i) s ↔ Different (s x) (s y) (s i) := by
  simp only [differentF,Different,exS,andS,valS,sat,push,Ne,Not]
theorem eZeroS (s : Nat → V) (w x y : Nat) :
    sat (eZeroF w x y) s ↔ Ezero (s w) (s x) (s y) := by
  simp only [eZeroF,Ezero,exS,andS,iffS,valS,sat,push,Not]
theorem maskS (s : Nat → V) (J o n i : Nat) :
    sat (maskF J o n i) s ↔ Mask (s J) (s o) (s n) (s i) := by
  simp only [maskF,Mask,exS,andS,valS,push]

variable {x y J n i k b c : V}
theorem zeroNe (hz : void z) (s : succ z o) : z ≠ o := by
  intro e
  subst o; exact hz z (succMem s)

theorem bitsCases (H : ZF V) (hz : void z) (s : succ z o) (t : Bits b) : b = z ∨ b = o := by
  obtain ⟨U,e⟩ := H.2.2.2.1 z o
  exact (e b).mp ((binaryCarrier H hz s e b).mpr t)

theorem finiteMasks (H : ZF V) (hw : omega w) (ad : AD w) (hz : void z)
    (s : succ z o) : ∃ J, Masks w J o := by
  obtain ⟨J,g,u⟩ := historyIndex H hw ad
  obtain ⟨z',zw',hz'⟩ := hw.1.1
  have eq := ext H (a:=z') (b:=z)
    (fun i => ⟨fun h => (hz' i h).elim,fun h => (hz i h).elim⟩)
  subst z'
  obtain ⟨o',ow,so⟩ := hw.1.2 _ zw'
  have eqo := succEq H so s
  subst o'
  refine ⟨J,?_,?_⟩
  · intro n _
    by_cases h : ∃ r, val J r n
    · obtain ⟨r,rn⟩ := h
      obtain ⟨d,dw,dr⟩ := (typed g rn).1
      refine ⟨d,dw,?_⟩
      rintro i ⟨p,pn,pi⟩
      have t := u p r n pn rn
      subst p
      exact (typed dr pi).1
    exact ⟨z,zw',fun _ ⟨p,pn,_⟩ => (h ⟨p,pn⟩).elim⟩
  · intro k kw A ak
    let T := fun i b : V => (i ∈ A ∧ b = o) ∨ (i ∉ A ∧ b = z)
    obtain ⟨r,rk,e⟩ := makeGraph (A:=el k) (B:=el w) H ⟨k,fun _ => Iff.rfl⟩ T
      (ex (both (pairF 1 2 0) (alt (both (.mem 2 3) (.eq 0 4))
        (both (.imp (.mem 2 3) .bot) (.eq 0 5)))))
      (push A (push o fun _ => z))
      (by intros; simp only [T,exS,andS,orS,pairS,sat,push,Not])
      (by rintro _ _ _ (⟨_,rfl⟩|⟨_,rfl⟩); exact ow; exact zw')
      (by
        intro i _
        by_cases ia : i ∈ A
        · exact ⟨o,fun b => by simp [T,ia]⟩
        exact ⟨z,fun b => by simp [T,ia]⟩)
    obtain ⟨n,rn⟩ := total g (show history w r from ⟨k,kw,rk⟩)
    refine ⟨n,(typed g rn).2,fun i => ⟨?_,fun ia =>
      ⟨r,rn,(e i o).mpr ⟨ak i ia,.inl ⟨ia,rfl⟩⟩⟩⟩⟩
    rintro ⟨p,pn,pi⟩
    have t := u p r n pn rn
    subst p
    rcases ((e _ _).mp pi).2 with l|l
    · exact l.1
    exact (zeroNe hz s l.2.symm).elim

theorem orbitCarrier (H : ZF V) (w : V) : internal (Orbit w) := by
  obtain ⟨z,ind⟩ := H.2.2.1
  obtain ⟨b,_,hb⟩ := ind.1
  obtain ⟨o,s⟩ := adjunction H b b
  obtain ⟨B,t⟩ := H.2.2.2.1 b o
  obtain ⟨X,d⟩ := graphSpace H w B
  have eq : el B = Bits := funext fun i => propext (binaryCarrier H hb s t i)
  have e (x) : x ∈ X ↔ RealTape w x := (d x).trans (by change graph x (el w) (el B) ↔ _; rw [eq]; rfl)
  obtain ⟨P,g⟩ := H.2.2.2.2.2.1 X
  obtain ⟨U,p⟩ := sep H P (Orbit w)
    (ex (both (binaryGraphF 2 0) (.all (iffF (.mem 0 2)
      (both (binaryGraphF 3 0) (eZeroF 3 1 0))))))
    (fun _ => w) (by
      intro; simp only [Orbit,cls,RealTape,exS,andS,iffS,binaryGraphS,eZeroS,sat,push]; rfl)
  refine ⟨U,fun A => (p A).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨x,_,f⟩
  exact (g A).mpr (fun y hy => (e y).mpr ((f y).mp hy).1)
end IU4104.Successive

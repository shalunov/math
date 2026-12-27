import IU4102FreeMasks
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def FreeReal (X I z g e k v : V) : Prop :=
  (BlankLetter X I z k ∧ v = e) ∨ ∃ x, ActiveLetter X I z k x ∧ val g x v

def freeRealF (X I z g e k v : Nat) : F :=
  alt (both (blankLetterF X I z k) (.eq v e))
    (ex (both (activeLetterF (X+1) (I+1) (z+1) (k+1) 0) (valF (g+1) 0 (v+1))))

theorem freeRealS (s : Nat → V) (X I z g e k v : Nat) :
    sat (freeRealF X I z g e k v) s ↔
      FreeReal (s X) (s I) (s z) (s g) (s e) (s k) (s v) := by
  simp only [freeRealF,FreeReal,orS,blankLetterS,andS,sat,exS,activeLetterS,valS,push]

def FreeReals (w X I z g e F₀ : V) : Prop :=
  fam F₀ (el w) ∧ ∀ k v, val F₀ k v ↔ k ∈ w ∧ FreeReal X I z g e k v

def freeRealsF (w X I z g e F₀ : Nat) : F :=
  both (rankFamF w F₀) <| .all <| .all <| iffF (valF (F₀+2) 1 0) <|
    both (.mem 1 (w+2)) (freeRealF (X+2) (I+2) (z+2) (g+2) (e+2) 1 0)

theorem freeRealsS (s : Nat → V) (w X I z g e F₀ : Nat) :
    sat (freeRealsF w X I z g e F₀) s ↔
      FreeReals (s w) (s X) (s I) (s z) (s g) (s e) (s F₀) := by
  simp only [freeRealsF,FreeReals,andS,rankFamS,sat,iffS,valS,freeRealS,push]

def FreePaths (w S X I b K z F₀ : V) : Prop :=
  fam F₀ (el w) ∧ ∀ k p, val F₀ k p ↔ k ∈ w ∧ FreePath w S X I b K z k p

def freePathsF (w S X I b K z F₀ : Nat) : F :=
  both (rankFamF w F₀) <| .all <| .all <| iffF (valF (F₀+2) 1 0) <|
    both (.mem 1 (w+2)) (freePathF (w+2) (S+2) (X+2) (I+2) (b+2) (K+2) (z+2) 1 0)

theorem freePathsS (s : Nat → V) (w S X I b K z F₀ : Nat) :
    sat (freePathsF w S X I b K z F₀) s ↔
      FreePaths (s w) (s S) (s X) (s I) (s b) (s K) (s z) (s F₀) := by
  simp only [freePathsF,FreePaths,andS,rankFamS,sat,iffS,valS,freePathS,push]

theorem Letters.makeReals (H : ZF V) {w d S C E Q X I z g e : V}
    (a : Letters w d S C X I) (tw : tower w d S C E Q)
    (zd : le z d) (zz : void z) (tag : ReservedTag C E z g e) :
    ∃ F₀, RealRoster w F₀ ∧ ∀ F₁, FreeReals w X I z g e F₁ ↔ F₁ = F₀ := by
  obtain ⟨F₀,g₀,e₀⟩ := codedGraph (A := el w) (T := row C z) H ⟨w,fun _ => Iff.rfl⟩
    (FreeReal X I z g e) (freeRealF 2 3 4 5 6 1 0) (push X (push I (push z (push g fun _ => e))))
    (by intros; simp only [freeRealS,push]) (by
      intro k _
      by_cases active : ∃ x, ActiveLetter X I z k x
      · obtain ⟨x,ax⟩ := active
        obtain ⟨v,xv⟩ := total tag.graph (a.letterCode ax)
        refine ⟨v,(typed tag.graph xv).2,fun y => ⟨?_,fun h => .inr ⟨x,ax,h.symm ▸ xv⟩⟩⟩
        rintro (⟨no,_⟩|⟨x',ax',xy⟩)
        · exact (no ⟨x,ax⟩).elim
        · exact IU4103.unique tag.graph ((a.unique H ax' ax) ▸ xy) xv
      · exact ⟨e,tag.reserved,fun y => ⟨fun h =>
          (h.resolve_right (fun ⟨x,ax,_⟩ => active ⟨x,ax⟩)).2,fun h => .inl ⟨active,h⟩⟩⟩)
  have spec : FreeReals w X I z g e F₀ := ⟨retype g₀ (fun _ _ _ => trivial),e₀⟩
  exact ⟨F₀,retype g₀ (fun _ _ v => (zeroCode tw zd zz).mp (typed g₀ v).2),
    fun F₁ => ⟨fun r => graphValUnique H r.1 g₀ (fun k x => (r.2 k x).trans (e₀ k x).symm),
      fun h => h.symm ▸ spec⟩⟩

theorem FreeReal.kernel (H : ZF V) {w d S C E Q X I Y J z g e k l x y : V}
    (left : FreeReal X I z g e k x) (right : FreeReal Y J z g e l y)
    (a : Letters w d S C X I) (a' : Letters w d S C Y J) (tw : tower w d S C E Q)
    (zd : le z d) (zz : void z) (tag : ReservedTag C E z g e) :
    x = y ↔ LetterEq E X I Y J z k l := by
  rcases left with ⟨bk,rfl⟩|⟨u,au,ux⟩ <;> rcases right with ⟨bl,rfl⟩|⟨v,av,vy⟩
  · exact ⟨fun _ => .inl ⟨bk,bl⟩,fun _ => rfl⟩
  · exact ⟨fun eq => (tag.outside v y vy ((rankZeroEquality H tw zd zz).mpr
      ⟨tag.reserved,(typed tag.graph vy).2,eq⟩)).elim,fun e => (e.blank.mp bk ⟨v,av⟩).elim⟩
  · exact ⟨fun eq => (tag.outside u x ux ((rankZeroEquality H tw zd zz).mpr
      ⟨tag.reserved,(typed tag.graph ux).2,eq.symm⟩)).elim,fun e => (e.blank.mpr bl ⟨u,au⟩).elim⟩
  · rw [a.eqActive H a' au av,← tag.exactKer u v x y ux vy,rankZeroEquality H tw zd zz]
    exact ⟨fun eq => ⟨(typed tag.graph ux).2,(typed tag.graph vy).2,eq⟩,fun e => e.2.2⟩

theorem Letters.makePaths (H : ZF V) {w d S C E Q X I b K z : V}
    (a : Letters w d S C X I) (hw : omega w) (lad : ladder w d S) (tw : tower w d S C E Q)
    (bd : le b d) (lb : lim b) (ik : inj K) (zw : z ∈ w) :
    ∃ F₀, graph F₀ (el w) (fun p => maps p w w) ∧
      ∀ F₁, FreePaths w S X I b K z F₁ ↔ F₁ = F₀ := by
  obtain ⟨F₀,g₀,e₀⟩ := codedGraph (A := el w) (T := fun p => maps p w w) H ⟨w,fun _ => Iff.rfl⟩
    (FreePath w S X I b K z) (freePathF 2 3 4 5 6 7 8 1 0)
    (push w (push S (push X (push I (push b (push K fun _ => z))))))
    (by intros; simp only [freePathS,push]) (fun k _ => a.makeFreePath H hw lad tw bd lb ik zw k)
  have spec : FreePaths w S X I b K z F₀ := ⟨retype g₀ (fun _ _ _ => trivial),e₀⟩
  exact ⟨F₀,g₀,fun F₁ => ⟨fun r => graphValUnique H r.1 g₀ (fun k x => (r.2 k x).trans (e₀ k x).symm),
      fun h => h.symm ▸ spec⟩⟩

end IU4102.Native

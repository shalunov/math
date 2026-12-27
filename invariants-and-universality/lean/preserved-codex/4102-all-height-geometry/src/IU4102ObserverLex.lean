import IU4102ObserverOpenMaps
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A U X E R a C g f t B Y Z F₀ θ I o : V}

def LexBefore (A B : V) : Prop :=
  ∃ i, i ∈ B ∧ i ∉ A ∧ ∀ j, j ∈ i → (j ∈ A ↔ j ∈ B)

def lexBeforeF (A B : Nat) : F :=
  ex (both (.mem 0 (B+1)) (both (.imp (.mem 0 (A+1)) .bot)
    (.all (.imp (.mem 0 1) (iffF (.mem 0 (A+2)) (.mem 0 (B+2)))))))

theorem lexBeforeS (s : Nat → V) (A B : Nat) :
    sat (lexBeforeF A B) s ↔
      LexBefore (s A) (s B) := by
  simp only [lexBeforeF,LexBefore,exS,andS,iffS,sat,Not,push]

def LexTest (p q x : V) : Prop :=
  ∃ A B, val p x A ∧ val q x B ∧ LexBefore A B

def lexTestF (p q x : Nat) : F :=
  ex (ex (both (valF (p+2) (x+2) 1) (both (valF (q+2) (x+2) 0) (lexBeforeF 1 0))))

theorem lexTestS (s : Nat → V) (p q x : Nat) :
    sat (lexTestF p q x) s ↔
      LexTest (s p) (s q) (s x) := by
  simp only [lexTestF,LexTest,exS,andS,valS,lexBeforeS,push]


theorem lexAsym (H : ZF V) (oθ : ord θ) (aθ : sub A θ) (bθ : sub B θ)
    (ab : LexBefore A B) (ba : LexBefore B A) : False := by
  obtain ⟨i,ib,ia,left⟩ := ab
  obtain ⟨j,ja,jb,right⟩ := ba
  rcases comparable H oθ (bθ i ib) (aθ j ja) with (ij|rfl)|ji
  · exact ia ((right i ij).mp ib)
  · exact ia ja
  · exact jb ((left j ji).mp ja)

theorem lexTotal (H : ZF V) (oθ : ord θ) (aθ : sub A θ) (bθ : sub B θ)
    (ab : ¬ LexBefore A B) (ba : ¬ LexBefore B A) : A = B := by
  obtain ⟨D,e⟩ := sep H θ (fun i => ¬ (i ∈ A ↔ i ∈ B))
    (.imp (iffF (.mem 0 1) (.mem 0 2)) .bot) (push A fun _ => B)
    (by intro; simp only [sat,iffS,push,Not])
  have clean : void D := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,id,min'⟩ := H.2.1 D hn
    obtain ⟨it,ne⟩ := (e i).mp id
    have same (j : V) (ji : j ∈ i) : j ∈ A ↔ j ∈ B :=
      Classical.byContradiction fun no => min' j ji ((e j).mpr ⟨oθ.1 i it j ji,no⟩)
    exact ne ⟨fun ia => Classical.byContradiction fun nb =>
      ba ⟨i,ia,nb,fun j ji => (same j ji).symm⟩,
      fun ib => Classical.byContradiction fun na => ab ⟨i,ib,na,same⟩⟩
  exact ext H fun i =>
    ⟨fun ia => Classical.byContradiction fun nb =>
      clean i ((e i).mpr ⟨aθ i ia,fun a => nb (a.mp ia)⟩),
      fun ib => Classical.byContradiction fun na =>
      clean i ((e i).mpr ⟨bθ i ib,fun a => na (a.mpr ib)⟩)⟩

def Exchanges (p q g h : V) : Prop :=
  ∀ r x y, val g r x → val h r y → ∀ A B, val p x A → val q x B → val p y B ∧ val q y A

def InsideWord (g x k : V) : Prop := ∀ r y, val g r y → SameWord x y k

theorem lexLocal (H : ZF V) (hw : omega w) (ad : AD w) (oθ : ord θ)
    (gp : graph p (RealStream w) (fun U => sub U θ))
    (gq : graph q (RealStream w) (fun U => sub U θ)) :
    ∃ x k, maps x w w ∧ k ∈ w ∧
      ∀ g h, OpenParam w g → OpenParam w h → InsideWord g x k → InsideWord h x k →
        Exchanges p q g h → ∃ T, RealTests w T ∧
          ∀ r y A B, Passes w T r → val g r y → val p y A → val q y B → A = B := by
  obtain ⟨X,hX⟩ := graphSpace H w w
  obtain ⟨L,eL⟩ := sep H X (LexTest p q) (lexTestF 1 2 0) (push p fun _ => q)
    (by intro; simp only [lexTestS,push])
  obtain ⟨x,k,D,gx,kw,tests,decision⟩ := localObserverDecision H hw ad L
  refine ⟨x,k,gx,kw,?_⟩
  intro g h g' h' inside inside' swap
  obtain ⟨T,gT,pass⟩ := doubleTests H hw tests g' h'
  refine ⟨T,gT,?_⟩
  intro r y A B rt ry ya yb
  obtain ⟨v,rv⟩ := total h'.fn (typed g'.fn ry).1
  obtain ⟨vb,va⟩ := swap r y v ry rv A B ya yb
  obtain ⟨py,pv⟩ := pass r y v ry rv rt
  have test {u U V' : V} (a : val p u U) (b : val q u V') : u ∈ L ↔ LexBefore U V' := by
    refine (eL u).trans ⟨?_,fun l => ⟨(hX u).mpr (typed gp a).1,U,V',a,b,l⟩⟩
    rintro ⟨_,U',V'',a',b',l⟩
    exact (unique gp a' a) ▸ (unique gq b' b) ▸ l
  have atY := inside r y ry
  have atV := inside' r v rv
  have aθ := (typed gp ya).2
  have bθ := (typed gq yb).2
  rcases decision with yes|no
  · exact (lexAsym H oθ aθ bθ ((test ya yb).mp (yes y (typed g'.fn ry).2 atY py))
      ((test vb va).mp (yes v (typed h'.fn rv).2 atV pv))).elim
  · exact lexTotal H oθ aθ bθ
      (fun ab => no y (typed g'.fn ry).2 atY py ((test ya yb).mpr ab))
      (fun ba => no v (typed h'.fn rv).2 atV pv ((test vb va).mpr ba))


end IU4102.Native

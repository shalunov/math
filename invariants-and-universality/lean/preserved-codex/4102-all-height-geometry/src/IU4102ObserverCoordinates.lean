import IU4102ObserverKU
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A U X E R a C g f t B Y Z F₀ θ I o : V}

def StreamDigit (I i r n y : V) : Prop :=
  ∃ m t, val r n m ∧ val I t m ∧ val t i y

def streamDigitF (I i r n y : Nat) : F :=
  ex (ex (both (valF (r+2) (n+2) 1) (both (valF (I+2) 0 1) (valF 0 (i+2) (y+2)))))

theorem streamDigitS (s : Nat → V) (I i r n y : Nat) :
    sat (streamDigitF I i r n y) s ↔
      StreamDigit (s I) (s i) (s r) (s n) (s y) := by
  simp only [streamDigitF,StreamDigit,exS,andS,valS,push]

def StreamRead (w I i r x : V) : Prop :=
  maps x w w ∧ ∀ n y, val x n y ↔ n ∈ w ∧ StreamDigit I i r n y

def streamReadF (w I i r x : Nat) : F :=
  both (mapsF x w w) (.all (.all (iffF (valF (x+2) 1 0)
    (both (.mem 1 (w+2)) (streamDigitF (I+2) (i+2) (r+2) 1 0)))))

theorem streamReadS (s : Nat → V) (w I i r x : Nat) :
    sat (streamReadF w I i r x) s ↔
      StreamRead (s w) (s I) (s i) (s r) (s x) := by
  simp only [streamReadF,StreamRead,andS,mapsS,sat,iffS,valS,streamDigitS,push]

structure BlockBank (w I b : V) : Prop where
  table : graph I (fun u => maps u b w) (el w)
  unique : inj I
  full : onto I (el w)

theorem BlockBank.read (H : ZF V) (bank : BlockBank w I b) (ib : i ∈ b) :
    ∃ p, graph p (RealStream w) (RealStream w) ∧
      ∀ r x, val p r x → ∀ n y, val x n y ↔ n ∈ w ∧ StreamDigit I i r n y := by
  obtain ⟨p,gp,ep⟩ := codedGraph (A := RealStream w) (T := RealStream w) H (graphSpace H w w)
    (StreamRead w I i) (streamReadF 2 3 4 1 0) (push w (push I fun _ => i))
    (by intros; simp only [streamReadS,push])
    (by
      intro r gr
      obtain ⟨x,gx,ex⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
        (StreamDigit I i r) (streamDigitF 2 3 4 1 0) (push I (push i fun _ => r))
        (by intros; simp only [streamDigitS,push])
        (by
          intro n nw
          obtain ⟨m,nm⟩ := total gr nw
          obtain ⟨t,tm⟩ := bank.full m (typed gr nm).2
          have gt := (typed bank.table tm).1
          obtain ⟨y,iy⟩ := total gt ib
          refine ⟨y,(typed gt iy).2,fun v => ⟨?_,fun eq => ⟨m,t,nm,tm,eq.symm ▸ iy⟩⟩⟩
          rintro ⟨m',t',nm',tm',iv⟩
          have em := IU4103.unique gr nm' nm
          subst m'
          have et := bank.unique t' t m tm' tm
          subst t'
          exact IU4103.unique gt iv iy)
      exact ⟨x,gx,fun y => ⟨fun h => graphValUnique H h.1 gx fun n v =>
        (h.2 n v).trans (ex n v).symm,fun e => e.symm ▸ (show StreamRead w I i r x from ⟨gx,ex⟩)⟩⟩)
  exact ⟨p,gp,fun r x rx => ((ep r x).mp rx).2.2⟩

theorem coordinatePreserves
    (read : ∀ r x, val p r x → ∀ n y, val x n y ↔ n ∈ w ∧ StreamDigit I i r n y)
    (rx : val p r x) (sy : val p s y) (same : SameWord r s k) : SameWord x y k := by
  intro n v nk
  rw [read r x rx n v,read s y sy n v]
  exact and_congr_right fun _ =>
    ⟨fun ⟨m,t,nm,tm,iv⟩ => ⟨m,t,(same n m nk).mp nm,tm,iv⟩,
     fun ⟨m,t,nm,tm,iv⟩ => ⟨m,t,(same n m nk).mpr nm,tm,iv⟩⟩

theorem twoWordUnique (H : ZF V) (zz : void z) (zo : succ z o) (ob : succ o b)
    (gp : maps p b w) (gq : maps q b w)
    (px : val p z x) (py : val p o y) (qx : val q z x) (qy : val q o y) : p = q := by
  apply graphValUnique H gp gq
  intro i u
  by_cases ib : i ∈ b
  · rcases (ob i).mp ib with io|rfl
    · rcases (zo i).mp io with iz|rfl
      · exact (zz i iz).elim
      · exact ⟨fun v => (unique gp px v) ▸ qx,fun v => (unique gq qx v) ▸ px⟩
    · exact ⟨fun v => (unique gp py v) ▸ qy,fun v => (unique gq qy v) ▸ py⟩
  · exact ⟨fun v => (ib (typed gp v).1).elim,fun v => (ib (typed gq v).1).elim⟩


end IU4102.Native

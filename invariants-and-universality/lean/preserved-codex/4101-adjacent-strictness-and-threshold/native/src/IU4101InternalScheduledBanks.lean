import IU4101InternalRankSlots
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def Assigned (Slots n : V) : Prop := ∃ i h k : V, val Slots i h ∧ val h k n

def BankAllowed (Banks Slots default n x : V) : Prop :=
  (∃ i h k B : V, val Slots i h ∧ val h k n ∧ val Banks i B ∧ x ∈ B) ∨
    (¬ Assigned Slots n ∧ x = default)

def assignedF (Slots n : Nat) : IU4102.F :=
  ex (ex (ex (both (valF (Slots+3) 2 1) (valF 1 0 (n+3)))))

theorem assignedS (s : Nat → V) (Slots n : Nat) :
    sat (assignedF Slots n) s ↔ Assigned (s Slots) (s n) := by
  simp only [assignedF,Assigned,exS,andS,valS,push]

def bankAllowedF (Banks Slots default n x : Nat) : IU4102.F :=
  alt (ex (ex (ex (ex (both (valF (Slots+4) 3 2)
    (both (valF 2 1 (n+4)) (both (valF (Banks+4) 3 0) (.mem (x+4) 0))))))))
    (both (.imp (assignedF Slots n) .bot) (.eq x default))

theorem bankAllowedS (s : Nat → V) (Banks Slots default n x : Nat) :
    sat (bankAllowedF Banks Slots default n x) s ↔
      BankAllowed (s Banks) (s Slots) (s default) (s n) (s x) := by
  simp only [bankAllowedF,BankAllowed,exS,andS,orS,valS,sat,assignedS,push]

theorem allowed_relation (H : ZF V) {w A Banks Slots default : V}
    (da : default ∈ A) (cover : ∀ i B : V, val Banks i B → sub B A) :
    ∃ T : V, ∀ n x : V, val T n x ↔
      n ∈ w ∧ BankAllowed Banks Slots default n x := by
  obtain ⟨B,hB⟩ := pairBound H w A
  obtain ⟨T,hT⟩ := sep H B (fun z => ∃ n x : V,
    n ∈ w ∧ pair z n x ∧ BankAllowed Banks Slots default n x)
    (ex (ex (both (.mem 1 3) (both (pairF 2 1 0) (bankAllowedF 4 5 6 1 0)))))
    (push w (push Banks (push Slots fun _ => default)))
    (by intros; simp only [exS,andS,sat,pairS,bankAllowedS,push])
  refine ⟨T,fun n x => ⟨?_,?_⟩⟩
  · rintro ⟨z,zt,hz⟩
    obtain ⟨_,i,y,iw,pr,allow⟩ := (hT z).mp zt
    obtain ⟨rfl,rfl⟩ := pairInj hz pr
    exact ⟨iw,allow⟩
  · rintro ⟨nw,allow⟩
    have xa : x ∈ A := by
      rcases allow with ⟨i,_,_,C,_,_,iC,hx⟩|⟨_,rfl⟩
      · exact cover i C iC x hx
      · exact da
    obtain ⟨z,hz⟩ := pairExists H n x
    exact ⟨z,(hT z).mpr ⟨hB n x z nw xa hz,n,x,nw,hz,allow⟩,hz⟩

theorem bank_allowed_exact {I Banks Slots fallback i h n k C y : V}
    (gB : fam Banks (el I)) (disjoint : ∀ i j h h' k l n : V,
      val Slots i h → val Slots j h' → val h k n → val h' l n → i = j ∧ k = l)
    (iC : val Banks i C) (ih : val Slots i h) (kn : val h k n) :
    BankAllowed Banks Slots fallback n y ↔ y ∈ C := by
  constructor
  · rintro (⟨j,h',l,B,jh,ln,jB,yb⟩|⟨not',_⟩)
    · obtain ⟨rfl,_⟩ := disjoint i j h h' k l n ih jh kn ln
      exact unique gB jB iC ▸ yb
    · exact (not' ⟨i,h,k,ih,kn⟩).elim
  · exact fun yC => .inl ⟨i,h,k,C,ih,kn,iC,yC⟩

theorem allowed_nonempty {I Banks Slots default : V} (gB : fam Banks (el I))
    (gS : fam Slots (el I)) (nonempty : ∀ i B : V, val Banks i B → ¬ void B) :
    ∀ n : V, ∃ x : V, BankAllowed Banks Slots default n x := by
  classical
  intro n
  by_cases h : Assigned Slots n
  · obtain ⟨i,s,k,is,kn⟩ := h
    obtain ⟨B,iB⟩ := total gB (typed gS is).1
    have ex : ∃ x : V, x ∈ B := Classical.byContradiction fun e =>
      nonempty i B iB (fun x hx => e ⟨x,hx⟩)
    obtain ⟨x,xb⟩ := ex
    exact ⟨x,.inl ⟨i,s,k,B,is,kn,iB,xb⟩⟩
  · exact ⟨default,.inr ⟨h,rfl⟩⟩


def AllowedFiber (A T n D : V) : Prop :=
  ∀ x : V, x ∈ D ↔ x ∈ A ∧ val T n x

def allowedFiberF (A T n D : Nat) : IU4102.F :=
  .all (iffF (.mem 0 (D+1)) (both (.mem 0 (A+1)) (valF (T+1) (n+1) 0)))

theorem allowedFiberS (s : Nat → V) (A T n D : Nat) :
    sat (allowedFiberF A T n D) s ↔ AllowedFiber (s A) (s T) (s n) (s D) := by
  simp only [allowedFiberF,AllowedFiber,iffS,sat,andS,valS,push]

theorem allowed_fallback (H : ZF V) (ac : IU4101.ChoiceInside V) {w A T : V}
    (populated : ∀ n : V, n ∈ w → ∃ x : V, x ∈ A ∧ val T n x) :
    ∃ b : V, maps b w A ∧ ∀ n x : V, val b n x → val T n x := by
  obtain ⟨P,hP⟩ := H.2.2.2.2.2.1 A
  obtain ⟨B,hB⟩ := sep H P (fun D => ¬ void D) (.imp (voidF 0) .bot)
    (fun _ => A) (by intros; simp only [sat,voidS,push])
  obtain ⟨f,fg,select⟩ := ac B (fun D db => ((hB D).mp db).2)
  obtain ⟨b,bg,rd⟩ := makeGraph (A := el w) (B := el A) H ⟨w,fun _ => Iff.rfl⟩
    (fun n x => ∃ D : V, AllowedFiber A T n D ∧ val f D x)
    (ex (both (pairF 1 2 0) (ex (both (allowedFiberF 4 5 3 0) (valF 6 0 1)))))
    (push A (push T fun _ => f))
    (by intros; simp only [exS,andS,pairS,allowedFiberS,valS,push])
    (fun n x _ ⟨D,read,fx⟩ => ((read x).mp (select D x fx)).1) (by
      intro n nw
      obtain ⟨D,hd⟩ := sep H A (fun x => val T n x) (valF 1 2 0)
        (push T fun _ => n) (by intros; simp only [valS,push])
      obtain ⟨x,xa,nx⟩ := populated n nw
      have db : D ∈ B := (hB D).mpr ⟨(hP D).mpr (fun y h => ((hd y).mp h).1),
        fun empty => empty x ((hd x).mpr ⟨xa,nx⟩)⟩
      obtain ⟨y,fy⟩ := total fg db
      refine ⟨y,fun z => ⟨?_,fun e => ⟨D,hd,e.symm ▸ fy⟩⟩⟩
      rintro ⟨D',hD',fz⟩
      have e := ext H fun t => (hD' t).trans (hd t).symm
      subst D'
      exact unique fg fz fy)
  exact ⟨b,bg,fun n x h => by
    obtain ⟨_,D,read,v⟩ := (rd n x).mp h
    exact ((read x).mp (select D x v)).2⟩


theorem scheduled_bank_forcing (H : ZF V) (ac : IU4101.ChoiceInside V)
    {w I A Banks Slots default : V} (hw : omega w) (defaultA : default ∈ A)
    (bs : fam Banks (el I)) (ss : fam Slots (el I))
    (cover : ∀ i C : V, val Banks i C → sub C A)
    (occupied : ∀ i C : V, val Banks i C → ¬ void C)
    (cofinal : ∀ i h k : V, val Slots i h → k ∈ w →
      ∃ j n : V, j ∈ w ∧ val h j n ∧ n ∈ w ∧ le k n)
    (disjoint : ∀ i j h h' k l n : V, val Slots i h → val Slots j h' →
      val h k n → val h' l n → i = j ∧ k = l) :
    ∃ T fallback P G : V,
      (∀ n x : V, val T n x ↔ n ∈ w ∧ BankAllowed Banks Slots default n x) ∧
      maps fallback w A ∧ (∀ n x : V, val fallback n x → val T n x) ∧
      (∀ p : V, p ∈ P ↔ TypedPartial w A T p) ∧
      (∀ p q : V, IU4101CodedForce.Below G p q ↔ p ∈ P ∧ q ∈ P ∧ sub q p) ∧
      IU4101CodedForce.Frame P G ∧
      ∀ i h B x : V, val Slots i h → val Banks i B → x ∈ B →
        ∃ D : V, IU4101CodedForce.Dense P G D ∧ ∀ q : V, q ∈ D ↔
          q ∈ P ∧ ∃ j n : V, val h j n ∧ val q n x := by
  obtain ⟨T,read⟩ := allowed_relation H defaultA cover
  obtain ⟨fallback,fb,ft⟩ := allowed_fallback H ac (w := w) (T := T) (A := A) (by
    intro n nw
    obtain ⟨x,allow⟩ := allowed_nonempty (default := default) bs ss occupied n
    refine ⟨x,?_,(read n x).mpr ⟨nw,allow⟩⟩
    rcases allow with ⟨i,_,_,B,_,_,ib,xb⟩|⟨_,rfl⟩
    · exact cover i B ib x xb
    · exact defaultA)
  obtain ⟨P,pp⟩ := typedConditions_exist H w A T hw
  obtain ⟨G,gg,frame⟩ := order_exists H P
  refine ⟨T,fallback,P,G,read,fb,ft,pp,gg,frame,?_⟩
  intro i h B x ih ib xb
  refine slot_range_dense H hw (cover i B ib x xb) pp gg fb ft ?_
  intro k kw
  obtain ⟨j,n,_,hj,nw,kn⟩ := cofinal i h k ih kw
  exact ⟨n,nw,kn,⟨j,hj⟩,(read n x).mpr
    ⟨nw,(bank_allowed_exact bs disjoint ib ih hj).mpr xb⟩⟩

end IU4101InternalCollapse

import IU4102GoodPoint
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def SupportBits (w x U : V) : Prop :=
  ∀ n, n ∈ U ↔ n ∈ w ∧ ∃ v, val x n v ∧ ¬ void v

def supportBitsF (w x U : Nat) : F :=
  .all <| iffF (.mem 0 (U+1)) <| both (.mem 0 (w+1)) <| ex <|
    both (valF (x+2) 1 0) (.imp (voidF 0) .bot)

theorem supportBitsS (s : Nat → V) (w x U : Nat) :
    sat (supportBitsF w x U) s ↔ SupportBits (s w) (s x) (s U) := by
  simp only [supportBitsF,SupportBits,sat,iffS,andS,exS,valS,voidS,push,Not]

theorem bitSupportExact (H : ZF V) {w x y U V' : V} (gx : graph x (el w) Bits)
    (gy : graph y (el w) Bits) (sx : SupportBits w x U) (sy : SupportBits w y V') :
    U = V' ↔ x = y := by
  constructor
  · rintro rfl
    have compare (n u v : V) (nu : val x n u) (nv : val y n v) : u = v := by
      have ex : ¬ void u ↔ ¬ void v := by
        constructor
        · intro h
          obtain ⟨_,t,nt,ht⟩ := (sy n).mp ((sx n).mpr ⟨(typed gx nu).1,u,nu,h⟩)
          exact (unique gy nt nv) ▸ ht
        · intro h
          obtain ⟨_,t,nt,ht⟩ := (sx n).mp ((sy n).mpr ⟨(typed gy nv).1,v,nv,h⟩)
          exact (unique gx nt nu) ▸ ht
      rcases (typed gx nu).2 with zu|⟨z,zz,sz⟩ <;> rcases (typed gy nv).2 with zv|⟨o,zo,so⟩
      · exact emptyEq H zu zv
      · exact (ex.mpr (fun h => h o (succMem so)) zu).elim
      · exact (ex.mp (fun h => h z (succMem sz)) zv).elim
      · exact succEq H sz ((emptyEq H zo zz) ▸ so)
    refine graphValUnique H gx gy fun n v => ⟨?_,?_⟩
    · intro nv
      obtain ⟨t,nt⟩ := total gy (typed gx nv).1
      exact (compare n v t nv nt).symm ▸ nt
    · intro nv
      obtain ⟨t,nt⟩ := total gx (typed gy nv).1
      exact (compare n t v nt nv) ▸ nt
  · rintro rfl
    exact ext H fun n => (sx n).trans (sy n).symm

def BitMasks (w x S : V) : Prop :=
  graph S (el w) (fun U => sub U w) ∧ ∀ k U, val S k U ↔ ∃ t, val x k t ∧ SupportBits w t U

def bitMasksF (w x S : Nat) : F :=
  both (maskGraphF w S) <| .all <| .all <| iffF (valF (S+2) 1 0) <|
    ex <| both (valF (x+3) 2 0) (supportBitsF (w+3) 0 1)

theorem bitMasksS (s : Nat → V) (w x S : Nat) :
    sat (bitMasksF w x S) s ↔ BitMasks (s w) (s x) (s S) := by
  simp only [bitMasksF,BitMasks,andS,maskGraphS,sat,iffS,valS,exS,supportBitsS,push]

theorem bitMasksExist (H : ZF V) {w x : V} {D : V → Prop} (gx : graph x (el w) D) :
    ∃ S, ∀ T, BitMasks w x T ↔ T = S := by
  obtain ⟨S,g,e⟩ := makeGraph (A := el w) (B := fun U => sub U w)
    H ⟨w,fun _ => Iff.rfl⟩ (fun k U => ∃ t, val x k t ∧ SupportBits w t U)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0) (supportBitsF 5 0 1)))))
    (push x fun _ => w) (by intros; simp only [exS,andS,pairS,valS,supportBitsS,push])
    (fun _ _ _ ⟨_,_,h⟩ n hn => ((h n).mp hn).1) (by
      intro k kw
      obtain ⟨t,kt⟩ := total gx kw
      obtain ⟨U,su⟩ := sep H w (fun n => ∃ v, val t n v ∧ ¬ void v)
        (ex (both (valF 2 1 0) (.imp (voidF 0) .bot))) (fun _ => t)
        (by intros; simp only [exS,andS,valS,voidS,sat,push,Not])
      refine ⟨U,fun T => ⟨?_,fun eq => ⟨t,kt,eq.symm ▸ (show SupportBits w t U from su)⟩⟩⟩
      rintro ⟨y,ky,sy⟩
      have eq := unique gx ky kt
      subst y
      exact ext H fun n => (sy n).trans (su n).symm)
  have bm : BitMasks w x S := ⟨g,fun k U => (e k U).trans
    (and_iff_right_of_imp fun ⟨_,kt,_⟩ => (typed gx kt).1)⟩
  exact ⟨S,fun T => ⟨fun t => graphValUnique H t.1 g fun k U =>
    (t.2 k U).trans (bm.2 k U).symm,fun e => e.symm ▸ bm⟩⟩

def RealRoster (w x : V) : Prop := graph x (el w) (fun t => graph t (el w) Bits)

def RosterSubset (x y : V) : Prop := ∀ k t, val x k t → ∃ l, val y l t

theorem rosterSubsetBits (H : ZF V) {w x y S T : V}
    (gx : RealRoster w x) (gy : RealRoster w y) (sx : BitMasks w x S) (sy : BitMasks w y T) :
    RosterSubset x y ↔ RosterSubset S T := by
  constructor
  · intro h k U ku
    obtain ⟨t,kt,tu⟩ := (sx.2 k U).mp ku
    obtain ⟨l,lt⟩ := h k t kt
    exact ⟨l,(sy.2 l U).mpr ⟨t,lt,tu⟩⟩
  · intro h k t kt
    obtain ⟨U,ku⟩ := total sx.1 (typed gx kt).1
    obtain ⟨l,lu⟩ := h k U ku
    obtain ⟨u,ku',su⟩ := (sx.2 k U).mp ku
    obtain ⟨v,lv,sv⟩ := (sy.2 l U).mp lu
    have e := (bitSupportExact H (typed gx ku').2 (typed gy lv).2 su sv).mp rfl
    exact ⟨l,(e.symm.trans (unique gx ku' kt)) ▸ lv⟩

theorem realRosterHit (H : ZF V) {w a L C E Q z x y : V}
    (tw : tower w a L C E Q) (za : le z a) (zz : void z) (gx : RankedRoster w C z x) :
    hit E z x y ↔ RosterSubset x y := by
  constructor
  · intro h k t kt
    obtain ⟨l,u,lu,tu⟩ := h k t kt
    exact ⟨l,((rankZeroEquality H tw za zz).mp tu).2.2.symm ▸ lu⟩
  · intro h k t kt
    obtain ⟨l,lt⟩ := h k t kt
    exact ⟨l,t,lt,(rankZeroEquality H tw za zz).mpr ⟨(typed gx kt).2,(typed gx kt).2,rfl⟩⟩

end IU4102.Native

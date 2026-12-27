import IU611GuessGame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


variable {R : M.obj → M.obj → Prop}

def Playable (M : Sets.{u}) (B g : M.obj) (R : M.obj → M.obj → Prop) (x p n j : M.obj) :=
  ∃ y w k, M.mem y B ∧ L.Agree M n p y ∧ M.atPair y n j ∧
    M.atPair g y w ∧ M.atPair w n k ∧ (R x j ↔ k = M.empty)

def Good (M : Sets.{u}) (B g : M.obj) (R : M.obj → M.obj → Prop) (x p n j : M.obj) :=
  Playable M B g R x p n j ∧ ∀ l, M.mem l j → ¬ Playable M B g R x p n l

def Replies (M : Sets.{u}) (B g : M.obj) (R : M.obj → M.obj → Prop) (x p q : M.obj) :=
  M.mem q B ∧ ∀ n j, M.mem n M.omega → M.atPair q n j → Good M B g R x p n j

theorem repliesDef (B g x : M.obj) (dr : DefRel M R) : DefRel M (Replies M B g R x) := by
  apply D.binary
  unfold Replies Good Playable
  repeat' first | apply two dr | apply D.agree | foStep

theorem goodExists (dr : DefRel M R) (p n : M.obj)
    (h : ∃ j, M.mem j M.omega ∧ Playable M B g R x p n j) :
    ∃ j, M.mem j M.omega ∧ Good M B g R x p n j := by
  obtain ⟨j,hj,w⟩ := h
  obtain ⟨i,hi,k,l⟩ := minimal (P:=Playable M B g R x p n)
    (by apply D.unary;unfold Playable;repeat' first | apply two dr | apply D.agree | foStep) hj w
  exact ⟨_,hi,k,fun _ e => l _ (omegaTrans M _ hi _ e) e⟩

theorem goodEq (hi : M.mem i M.omega) (hj : M.mem j M.omega)
    (u : Good M B g R x p n i) (v : Good M B g R x p n j) : i = j :=
  leastUnique (memberOrd (omegaOrdinal M) hi) (memberOrd (omegaOrdinal M) hj) u.1 v.1 u.2 v.2

theorem replyExists (dr : DefRel M R) (hb : Space M B)
    (h : ∀ n, M.mem n M.omega → ∃ j, M.mem j M.omega ∧ Playable M B g R x p n j) :
    ∃ q, M.mem q B ∧ Replies M B g R x p q := by
  obtain ⟨q,m,l⟩ := makeGraph (P:=Good M B g R x p)
    (by apply D.binary;unfold Good Playable;repeat' first | apply two dr | apply D.agree | foStep)
    (fun n hn => goodExists dr p n (h n hn)) (fun _ _ _ _ hi hj => goodEq hi hj)
  refine ⟨q,(hb _).mpr m,(hb _).mpr m,?_⟩
  intro _ _ hn k
  rw [(val (graph m) k).2]
  exact l _ hn

theorem playableMove (hb : Space M B) (hp : M.mem p B) (hq : M.mem q B)
    (hn : M.mem n M.omega) (e : IU611.Agree M n p q)
    (h : Playable M B g R x p n j) : Playable M B g R x q n j := by
  obtain ⟨y,w,k,hy,l,u⟩ := h
  refine ⟨_,w,k,hy,?_,u⟩
  apply (agreeIff ((hb _).mp hq) ((hb _).mp hy) hn).mpr
  intro i hi
  have b := omegaTrans M _ hn _ hi
  have r := e _ hi
  rw [getMap ((hb _).mp hp) b,getMap ((hb _).mp hq) b] at r
  exact r.symm.trans ((agreeIff ((hb _).mp hp) ((hb _).mp hy) hn).mp l i hi)

theorem replyCausal (hb : Space M B) (hn : M.mem n M.omega)
    (hp : M.mem p B) (hq : M.mem q B) (u : Replies M B g R x p v) (w : Replies M B g R x q t)
    (e : IU611.Agree M n p q) : get M v n = get M t n := by
  have m := (hb _).mp u.1
  have l := (hb _).mp w.1
  have k := u.2 _ _ hn (m.2 _ hn).2
  rw [getMap m hn,getMap l hn]
  refine goodEq (m.2 _ hn).1 (l.2 _ hn).1 ?_ (w.2 _ _ hn (l.2 _ hn).2)
  exact ⟨playableMove hb hp hq hn e k.1,fun _ b y => k.2 _ b
    (playableMove hb hq hp hn (fun _ h => (e _ h).symm) y)⟩

theorem replyCorrect (hb : Space M B) (mg : M.Map g B B) (hg : Causal M B g false)
    (h : Replies M B g R x p p) : Guesses M R x p (M.app g p) := by
  intro n j k hn hj hk
  obtain ⟨y,w,l,hy,e,t,b,d,u⟩ := (h.2 _ _ hn hj).1
  have my := (hb _).mp hy
  have mp := (hb _).mp h.1
  have eq := hg n hn p y h.1 hy (by
    intro i hi
    change M.mem i (M.succ n) at hi
    rcases succMem.mp hi with r|rfl
    · exact (agreeIff mp my hn).mp e i r
    exact (val (graph mp) hj).2.symm.trans (val (graph my) t).2)
  rw [(val (graph mg) b).2] at d
  rw [(val (graph ((hb _).mp (mg.2 _ h.1).1)) hk).2,eq,
    ← (val (graph ((hb _).mp (mg.2 _ hy).1)) d).2]
  exact u

theorem blocked (dr : DefRel M R) (hb : Space M B) (mg : M.Map g B B)
    (hg : Causal M B g false) (win : ∀ p, M.mem p B → ¬ GuessPay M R a p (M.app g p))
    (hx : M.mem x a) :
    ∃ p n, M.mem p B ∧ M.mem n M.omega ∧
      ∀ j, M.mem j M.omega → ¬ Playable M B g R x p n j := by
  apply Classical.byContradiction
  intro ne
  have total (p) (_ : M.mem p B) : ∃ q, M.mem q B ∧ Replies M B g R x p q := by
    apply replyExists dr hb
    intro n hn
    apply Classical.byContradiction
    exact fun h => ne ⟨p,n,by assumption,hn,fun j hj k => h ⟨j,hj,k⟩⟩
  obtain ⟨p,hp,k⟩ := fixedBy hb (repliesDef B g x dr) total
    (fun _ hn _ _ _ _ hp hq u w => replyCausal hb hn hp hq u w)
  exact win p hp ⟨_,hx,replyCorrect hb mg hg k⟩

end IU611.Hjorth

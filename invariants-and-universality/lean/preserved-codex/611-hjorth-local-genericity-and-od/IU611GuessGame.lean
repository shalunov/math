import IU611ODHierarchy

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

theorem selectLeast (o : M.Ordinal d) (dr : DefRel M R)
    (total : ∀ x, M.mem x a → ∃ i, M.mem i d ∧ R x i)
    (separates : ∀ x y i, M.mem x a → M.mem y a → M.mem i d → R x i → R y i → x = y) :
    M.AtMost a d := by
  let P := fun x i => R x i ∧ ∀ j, M.mem j i → ¬ R x j
  have ht (x) (hx : M.mem x a) : ∃ i, M.mem i d ∧ P x i := by
    obtain ⟨i,hi,w⟩ := total x hx
    obtain ⟨j,hj,k,l⟩ := minimal (P:=R x)
      (by apply D.unary;apply two dr <;> repeat' foStep) hi w
    exact ⟨_,hj,k,fun t e => l _ (o.1 _ hj _ e) e⟩
  obtain ⟨f,m,k⟩ := makeGraph (P:=P)
    (by apply D.binary;unfold P;repeat' first | apply two dr | foStep) ht
    (fun _ _ _ _ hi hj u v => leastUnique (memberOrd o hi) (memberOrd o hj) u.1 v.1 u.2 v.2)
  exact ⟨f,m,fun _ _ hx hy e => separates _ _ _ hx hy (m.2 _ hy).1
    (e ▸ (k _ hx).1) (k _ hy).1⟩

theorem odRank {u : M.obj} (h : ∀ x, M.mem x a → OD M u v x) :
    ∃ d, M.Ordinal d ∧ M.AtMost a d := by
  obtain ⟨d,o,t⟩ := sufficientOrdinal u v a
  exact ⟨_,o,selectLeast (R:=fun x i => EvalOD M u v i x) o
    (by apply D.binary;apply D.evalOD <;> repeat' foStep) (fun _ hx => t _ hx (h _ hx))
    (fun _ _ _ _ _ _ g k => g.functional k)⟩

def Guesses (M : Sets.{u}) (R : M.obj → M.obj → Prop) (x p q : M.obj) :=
  ∀ i j k, M.mem i M.omega → M.atPair p i j → M.atPair q i k → (R x j ↔ k = M.empty)

def GuessPay (M : Sets.{u}) (R : M.obj → M.obj → Prop) (a p q : M.obj) :=
  ∃ x, M.mem x a ∧ Guesses M R x p q

theorem guessDef (dr : DefRel M R) (a : M.obj) : DefRel M (GuessPay M R a) := by
  apply D.binary
  unfold GuessPay Guesses
  repeat' first | apply two dr | foStep

theorem bitsEq (ha : M.mem a M.two) (hb : M.mem b M.two)
    (h : a = M.empty ↔ b = M.empty) : a = b := by
  rcases bitCases ha with e|e
  · exact e.trans (h.mp e).symm
  rcases bitCases hb with k|k
  · exact (h.mpr k).trans k.symm
  exact e.trans k.symm

theorem playUnique (hb : Space M B) (mf : M.Map f B B) (hf : Causal M B f true)
    (mp : M.Map p M.omega M.two) (mq : M.Map q M.omega M.two)
    (hp : M.mem p B) (hq : M.mem q B) (u : Guesses M R x (M.app f p) p)
    (v : Guesses M R x (M.app f q) q) : p = q := by
  have step (n) (hn : M.mem n M.omega) (e : L.Agree M n p q) : M.app p n = M.app q n := by
    have eq := hf n hn p q hp hq ((agreeIff mp mq hn).mp e)
    have l := u _ _ _ hn (((hb _).mp (mf.2 _ hp).1).2 _ hn).2 (mp.2 _ hn).2
    have k := v _ _ _ hn (((hb _).mp (mf.2 _ hq).1).2 _ hn).2 (mq.2 _ hn).2
    rw [eq] at l
    exact bitsEq (mp.2 _ hn).1 (mq.2 _ hn).1 (l.symm.trans k)
  have h : ∀ n, M.mem n M.omega → L.Agree M n p q := by
    apply induct (P:=fun n => L.Agree M n p q)
    · apply D.unary;apply D.agree <;> repeat' foStep
    · exact fun _ _ _ l => False.elim (z.empty_spec _ l)
    intro n hn e i j k hi w t
    rcases succMem.mp hi with r|rfl
    · exact e _ _ _ r w t
    rw [(val (graph mp) w).2,(val (graph mq) t).2,step _ hn e]
  exact graphExt (graph mp) (graph mq) (fun _ hn => step _ hn (h _ hn))

theorem firstCannotWin (ad : AD M) (hb : Space M B) (dr : DefRel M R)
    (o : M.Ordinal d) (h : M.AtMost a d) (mf : M.Map f B B) (hf : Causal M B f true)
    (win : ∀ p, M.mem p B → GuessPay M R a (M.app f p) p) : False := by
  obtain ⟨c,q,_,hc,hq,_⟩ := qhc_verified ad
  obtain ⟨g,mg,inj⟩ := h
  have sub (p) (hp : M.mem p c) : M.mem p B := (hb _).mpr (cantorBaire hc hp)
  have cd : M.AtMost c d := by
    apply selectLeast (R:=fun p i => ∃ s x, M.atPair f p s ∧ M.mem x a ∧
      M.atPair g x i ∧ Guesses M R x s p) o
    · apply D.binary;unfold Guesses;repeat' first | apply two dr | foStep
    · intro p hp
      obtain ⟨x,hx,u⟩ := win p (sub p hp)
      exact ⟨_,(mg.2 _ hx).1,_,_,(mf.2 _ (sub p hp)).2,hx,(mg.2 _ hx).2,u⟩
    rintro p y _ hp hy _ ⟨s,x,k,hx,l,u⟩ ⟨t,w,m,hw,n,v⟩
    obtain rfl := inj _ _ hx hw ((val (graph mg) l).2.symm.trans (val (graph mg) n).2)
    rw [(val (graph mf) k).2] at u
    rw [(val (graph mf) m).2] at v
    exact playUnique hb mf hf ((hc _).mp hp) ((hc _).mp hy) (sub _ hp) (sub _ hy) u v
  apply noInjectionPower ad hc hq o
  refine atMostTrans (subsetInj ?_) (powersMono cd)
  intro w hw
  obtain ⟨_,_,k⟩ := (hq _).mp hw
  exact (z.power_spec ..).mpr (fun _ e => ((k _).mp e).1)

end IU611.Hjorth

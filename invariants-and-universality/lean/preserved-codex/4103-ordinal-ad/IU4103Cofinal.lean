import IU4103Lists
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

def listed (f t b n z : V) := z = b ∨ z ∈ t ∧ ∃ k, k ∈ n ∧ val f z k
def peak (f t b n c : V) := listed f t b n c ∧ ∀ z, listed f t b n z → le z c
def cofinalAt (f t b n y : V) := ∃ c, peak f t b n c ∧ succ c y

def listedF (f t b n z : Nat) : F :=
  (alt (.eq z b) (both (.mem z t) (ex (both (.mem 0 (n+1)) (valF (f+1) (z+1) 0)))))

theorem listedS (s : Nat → V) (f t b n z : Nat) :
    sat (listedF f t b n z) s ↔ listed (s f) (s t) (s b) (s n) (s z) := by
  simp only [listedF,listed,orS,sat,andS,exS,valS,push]

def peakF (f t b n c : Nat) : F :=
  (both (listedF f t b n c) (.all (.imp (listedF (f+1) (t+1) (b+1) (n+1) 0) (alt (.mem 0 (c+1)) (.eq 0 (c+1))))))

theorem peakS (s : Nat → V) (f t b n c : Nat) :
    sat (peakF f t b n c) s ↔ peak (s f) (s t) (s b) (s n) (s c) := by
  simp only [peakF,peak,le,andS,listedS,sat,orS,push]

def succF (x y : Nat) : F :=
  (.all (iffF (.mem 0 (y+1)) (alt (.mem 0 (x+1)) (.eq 0 (x+1)))))

theorem succS (s : Nat → V) (x y : Nat) :
    sat (succF x y) s ↔ succ (s x) (s y) := by
  simp only [succF,succ,sat,iffS,orS,push]

def cofinalAtF (f t b n y : Nat) : F :=
  (ex (both (peakF (f+1) (t+1) (b+1) (n+1) 0) (succF 0 (y+1))))

theorem cofinalAtS (s : Nat → V) (f t b n y : Nat) :
    sat (cofinalAtF f t b n y) s ↔ cofinalAt (s f) (s t) (s b) (s n) (s y) := by
  simp only [cofinalAtF,cofinalAt,exS,andS,peakS,succS,push]


theorem listedBelow {f t b n z : V} (bt : b ∈ t) (l : listed f t b n z) : z ∈ t :=
  l.elim (fun e => e.symm ▸ bt) And.left

theorem leTrans {x y z : V} (oz : ord z) (h : le x y) (k : le y z) : le x z :=
  h.elim (fun p => .inl (subOfLe oz k x p)) (fun e => e.symm ▸ k)

theorem peaks (H : ZF V) {w f t b : V} (hw : omega w) (ht : ord t) (bt : b ∈ t)
    (inj : ∀ x y i, val f x i → val f y i → x = y) :
    ∀ n, n ∈ w → ∃ c, peak f t b n c := by
  obtain ⟨D,d⟩ := sep H w (fun n => ∃ c, peak f t b n c)
    (ex (peakF 2 3 4 1 0)) (push f (push t (fun _ => b)))
    (by intro; simp only [exS,peakS,push])
  have ind : induct D := by
    constructor
    · obtain ⟨z,zw,hz⟩ := hw.1.1
      refine ⟨z,(d z).mpr ⟨zw,b,.inl rfl,?_⟩,hz⟩
      rintro y (e|⟨_,k,hk,_⟩)
      · exact .inr e
      · exact (hz k hk).elim
    · intro n hn
      obtain ⟨nw,c,lc,mx⟩ := (d n).mp hn
      obtain ⟨m,mw,s⟩ := hw.1.2 n nw
      have keep : listed f t b m c := by
        rcases lc with e|⟨h,i,k,v⟩
        · exact .inl e
        · exact .inr ⟨h,i,(s i).mpr (.inl k),v⟩
      have split (z : V) (k : listed f t b m z) :
          listed f t b n z ∨ (z ∈ t ∧ val f z n) := by
        rcases k with e|⟨h,i,hi,v⟩
        · exact .inl (.inl e)
        rcases (s i).mp hi with l|l
        · exact .inl (.inr ⟨h,i,l,v⟩)
        · exact .inr ⟨h,l ▸ v⟩
      refine ⟨m,(d m).mpr ⟨mw,?_⟩,s⟩
      by_cases new : ∃ x, x ∈ t ∧ val f x n
      · obtain ⟨x,xt,xn⟩ := new
        rcases comparable H ht xt (listedBelow bt lc) with l|l
        · refine ⟨c,keep,?_⟩
          intro z k
          rcases split z k with old|⟨_,zn⟩
          · exact mx z old
          · exact (inj x z n xn zn) ▸ l
        · refine ⟨x,.inr ⟨xt,n,(s n).mpr (.inr rfl),xn⟩,?_⟩
          intro z k
          rcases split z k with old|⟨_,zn⟩
          · exact leTrans (ordMember ht xt) (mx z old) (.inl l)
          · exact .inr (inj z x n zn xn)
      · exact ⟨c,keep,fun z k => (split z k).elim (mx z) (fun p => (new ⟨z,p⟩).elim)⟩
  exact fun n nw => ((d n).mp (hw.2 D ind n nw)).2

/-- Fixed real enumeration supplies all stages below each internal limit,
with a strictly larger member than the requested point. -/
theorem cofinalSequence (H : ZF V) {w a f t b : V} (hw : omega w) (ha : ord a)
    (hf : graph f (el a) (el w)) (inj : ∀ x y i, val f x i → val f y i → x = y)
    (ht : ord t) (lt : lim t) (ta : le t a) (bt : b ∈ t) :
    ∃ r, graph r (el w) (el t) ∧
      (∀ n y, val r n y ↔ n ∈ w ∧ cofinalAt f t b n y) ∧
      (∀ n y, val r n y → b ∈ y) ∧
      (∀ n m y z, sub n m → val r n y → val r m z → sub y z) ∧
      ∀ x, x ∈ t → ∃ n y, val r n y ∧ x ∈ y := by
  obtain ⟨r,g,e⟩ := makeGraph (A := el w) (B := el t) H ⟨w,fun _ => Iff.rfl⟩
    (cofinalAt f t b) (ex (both (pairF 1 2 0) (cofinalAtF 3 4 5 2 0)))
    (push f (push t (fun _ => b))) (by intros; simp only [exS,andS,pairS,cofinalAtS,push])
    (by
      rintro n y _ ⟨c,hc,s⟩
      have ct := listedBelow bt hc.1
      have oy := succOrd (ordMember ht ct) s
      rcases compareOrd H oy ht with (l|l)|l
      · exact l
      · exact (lt.2 ⟨c,l ▸ s⟩).elim
      · rcases (s t).mp l with h|h
        · exact (asymm H h ct).elim
        · exact (asymm H (h ▸ ct) (h ▸ ct)).elim)
    (by
      intro n nw
      obtain ⟨c,p⟩ := peaks H hw ht bt inj n nw
      obtain ⟨y,s⟩ := adjunction H c c
      refine ⟨y,fun z => ⟨fun ⟨d,q,u⟩ => ?_,fun k => ⟨c,p,k.symm ▸ s⟩⟩⟩
      have eq := antisymm H (p.2 d q.1) (q.2 c p.1)
      subst d
      exact ext H fun x => (u x).trans (s x).symm)
  refine ⟨r,g,e,?_,?_,?_⟩
  · intro n y v
    obtain ⟨_,c,p,s⟩ := (e n y).mp v
    exact (s b).mpr (p.2 b (.inl rfl))
  · intro n m y z l h k
    obtain ⟨_,c,p,s⟩ := (e n y).mp h
    obtain ⟨_,d,q,u⟩ := (e m z).mp k
    have cd : le c d := by
      apply q.2
      rcases p.1 with eq|⟨ct,i,ni,v⟩
      · exact .inl eq
      · exact .inr ⟨ct,i,l i ni,v⟩
    exact fun x hx => (u x).mpr (leTrans (ordMember ht (listedBelow bt q.1)) ((s x).mp hx) cd)
  · intro x xt
    obtain ⟨i,xi⟩ := total hf (subOfLe ha ta x xt)
    obtain ⟨n,nw,s⟩ := hw.1.2 i (typed hf xi).2
    obtain ⟨y,ny⟩ := total g nw
    obtain ⟨_,c,p,u⟩ := (e n y).mp ny
    exact ⟨n,y,ny,(u x).mpr (p.2 x (.inr ⟨xt,i,(s i).mpr (.inr rfl),xi⟩))⟩
end IU4103

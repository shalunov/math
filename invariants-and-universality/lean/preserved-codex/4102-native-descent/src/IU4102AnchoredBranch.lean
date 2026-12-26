import IU4102UnfoldedRecords
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Acceptance of an actual finite word against the requested value at
the zero-based rung n. The address decoder reads this word and no
arbitrary choice of a representative. -/
def WordSymbol (L W R E K i n t : V) : Prop :=
  ∃ j b g q x y, rel L i n j ∧ val W j b ∧ val b t q ∧
    val R j g ∧ val g q x ∧ val K n y ∧ rel E j x y

def wordSymbolF (L W R E K i n t : Nat) : F :=
  ex <| ex <| ex <| ex <| ex <| ex <| both (relF (L+6) (i+6) (n+6) 5) <|
    both (valF (W+6) 5 4) <| both (valF 4 (t+6) 2) <|
    both (valF (R+6) 5 3) <| both (valF 3 2 1) <| both (valF (K+6) (n+6) 0) (relF (E+6) 5 1 0)

theorem wordSymbolS (s : Nat → V) (L W R E K i n t : Nat) :
    sat (wordSymbolF L W R E K i n t) s ↔
      WordSymbol (s L) (s W) (s R) (s E) (s K) (s i) (s n) (s t) := by
  simp only [wordSymbolF,WordSymbol,exS,andS,valS,relS,push]

def DigitAccepted (L W R E K i n h k : V) : Prop :=
  ∃ t, appendAt h n k t ∧ WordSymbol L W R E K i n t

def digitAcceptedF (L W R E K i n h k : Nat) : F :=
  ex (both (appendAtF (h+1) (n+1) (k+1) 0) (wordSymbolF (L+1) (W+1) (R+1) (E+1) (K+1) (i+1) (n+1) 0))

theorem digitAcceptedS (s : Nat → V) (L W R E K i n h k : Nat) :
    sat (digitAcceptedF L W R E K i n h k) s ↔
      DigitAccepted (s L) (s W) (s R) (s E) (s K) (s i) (s n) (s h) (s k) := by
  simp only [digitAcceptedF,DigitAccepted,exS,andS,appendAtS,wordSymbolS,push]

def LeastAcceptedDigit (L W R E K i n h k : V) : Prop :=
  DigitAccepted L W R E K i n h k ∧ ∀ l, l ∈ k → ¬ DigitAccepted L W R E K i n h l

def leastAcceptedDigitF (L W R E K i n h k : Nat) : F :=
  both (digitAcceptedF L W R E K i n h k) <|
    .all (.imp (.mem 0 (k+1)) (.imp (digitAcceptedF (L+1) (W+1) (R+1) (E+1) (K+1) (i+1) (n+1) (h+1) 0) .bot))

theorem leastAcceptedDigitS (s : Nat → V) (L W R E K i n h k : Nat) :
    sat (leastAcceptedDigitF L W R E K i n h k) s ↔
      LeastAcceptedDigit (s L) (s W) (s R) (s E) (s K) (s i) (s n) (s h) (s k) := by
  simp only [leastAcceptedDigitF,LeastAcceptedDigit,andS,digitAcceptedS,sat,push,Not]

theorem leastAcceptedDigitExists (H : ZF V) {w L W R E K i n h : V}
    (hw : omega w) (someK : ∃ k, k ∈ w ∧ DigitAccepted L W R E K i n h k) :
    ∃ k, k ∈ w ∧ ∀ l, l ∈ w → (LeastAcceptedDigit L W R E K i n h l ↔ l = k) := by
  obtain ⟨T,t⟩ := sep H w (DigitAccepted L W R E K i n h)
    (digitAcceptedF 1 2 3 4 5 6 7 8 0)
    (push L (push W (push R (push E (push K (push i (push n fun _ => h)))))))
    (by intros; simp only [digitAcceptedS,push])
  obtain ⟨x,xw,hx⟩ := someK
  obtain ⟨k,kT,mk⟩ := H.2.1 T (fun e => e x ((t x).mpr ⟨xw,hx⟩))
  obtain ⟨kw,kk⟩ := (t k).mp kT
  have min' : LeastAcceptedDigit L W R E K i n h k := ⟨kk,
    fun l lk hh => mk l lk ((t l).mpr ⟨(omegaOrd H hw).1 k kw l lk,hh⟩)⟩
  refine ⟨k,kw,fun l lw => ⟨?_,fun e => e.symm ▸ min'⟩⟩
  intro spec
  rcases comparable H (omegaOrd H hw) lw kw with (e|e)|e
  · exact (min'.2 l e spec.1).elim
  · exact e
  · exact (spec.2 k e min'.1).elim

theorem prefixAppendExact (H : ZF V) {w p n h k t : V} (hw : omega w)
    (nw : n ∈ w) (hp : maps p w w) (bh : past p n h)
    (nk : val p n k) (ap : appendAt h n k t) :
    PhysicalPrefix w p n t := by
  obtain ⟨b,bw,sb⟩ := hw.1.2 n nw
  refine ⟨b,bw,sb,?_⟩
  intro z
  constructor
  · intro zt
    rcases (ap z).mp zt with zh|p'
    · obtain ⟨zp,m,mn,gr⟩ := (bh z).mp zh
      exact ⟨zp,m,(sb m).mpr (.inl mn),gr⟩
    · obtain ⟨y,yp,yn⟩ := nk
      have eq := pairEq H p' yn
      exact ⟨eq.symm ▸ yp,n,(sb n).mpr (.inr rfl),k,p'⟩
  · rintro ⟨zp,m,mb,x,zmx⟩
    rcases (sb m).mp mb with mn|e
    · exact (ap z).mpr (.inl ((bh z).mpr ⟨zp,m,mn,x,zmx⟩))
    · subst m
      have e := unique hp (show val p n x from ⟨z,zp,zmx⟩) nk
      exact (ap z).mpr (.inr (e ▸ zmx))

/-- A requested sequence available as a child of *every* physical
parent has one actual internal branch. Select digits by minimum
natural number, introducing neither countable choice nor an
external branch witness. The all-parent law here is a genuine
input, not a claim that an entire rank code ignores its parent. -/
theorem actualAnchoredBranch (H : ZF V) {w L W R E K i : V} (hw : omega w)
    (supply : ∀ n, n ∈ w → ∀ h, maps h n w →
      ∃ k, k ∈ w ∧ DigitAccepted L W R E K i n h k) :
    ∃ p, maps p w w ∧ ∀ n, n ∈ w →
      ∃ t, PhysicalPrefix w p n t ∧ WordSymbol L W R E K i n t := by
  obtain ⟨p,hp,rec⟩ := play H (omegaOrd H hw) (LeastAcceptedDigit L W R E K i)
    (leastAcceptedDigitF 3 4 5 6 7 8 2 1 0)
    (push L (push W (push R (push E (push K fun _ => i)))))
    (by intros; simp only [leastAcceptedDigitS,push])
    (fun n nw h h' => leastAcceptedDigitExists H hw (supply n nw h h'))
  refine ⟨p,hp,?_⟩
  intro n nw
  obtain ⟨h,bh⟩ := pastExists H p n
  obtain ⟨k,nk⟩ := total hp nw
  obtain ⟨t,ap,st⟩ := (rec n nw h bh k nk).1
  exact ⟨t,prefixAppendExact H hw nw hp bh nk ap,st⟩

theorem anchoredBranchReads (H : ZF V) {w a L W R C E Q K i : V}
    (hw : omega w) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : le i a) (il : lim i) (hR : fam R (el i))
    (good : ∀ j g, val R j g → RankedRoster w C j g)
    (hW : PhysicalWordBank w L i W) (dom : ∀ k, LadderDomain L i k ↔ k ∈ w)
    (K' : LimitCode L C i K)
    (supply : ∀ n, n ∈ w → ∀ h, maps h n w →
      ∃ k, k ∈ w ∧ DigitAccepted L W R E K i n h k) :
    ∃ path f, maps path w w ∧ PathOutput w L W R i path f ∧ rel E i f K := by
  obtain ⟨path,hp,br⟩ := actualAnchoredBranch H hw supply
  obtain ⟨f,cf,ef⟩ := actualPathOutput H hw lad tw ia il hp hR good hW dom
  have out := (ef f).mpr rfl
  refine ⟨path,f,hp,out,(relSame H tw ia).mpr
    ⟨cf,(limitDiagramRow tw ia il K).mpr K',.inr (.inr ⟨il,?_⟩)⟩⟩
  intro n j x y nj kx ky
  have nw := (dom n).mp ⟨j,nj⟩
  obtain ⟨t,pt,j',b,g,q,x',y',nj',jb,bq,jg,gx,ky',xy⟩ := br n nw
  have e := ladderRankUnique lad nj' nj
  subst j'
  have e := unique K'.1 ky' ky
  subst y'
  have f' := (out.2 n x').mpr ⟨nw,j,t,b,g,q,nj,pt,jb,bq,jg,gx⟩
  exact (unique out.1 f' kx) ▸ xy

end IU4102.Native

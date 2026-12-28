import IU4102LockedRows
import IU4102PairInstall
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W k i j c c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ A M N Y M' N' Y' I z o e B d : V}
variable {local₂ : Prop}

/-- Replace exactly the links of row i pointing to private slots.
Every other rank, including the entire split payload, comes from M. -/
def PrivateMix (w a i c M N Y : V) : Prop :=
  RawAddressData w a Y ∧ (∀ r, r ≠ i → ∀ f, val M r f ↔ val Y r f) ∧
    ∀ m t, m ∈ w → t ∈ w →
      (Incident c t → (LinkBit Y i m t ↔ LinkBit M i m t)) ∧
      (¬ Incident c t → (LinkBit Y i m t ↔ LinkBit N i m t))

theorem privateMix (H : ZF V) (ki : succ k i)
    (rm : RawAddressData w a M) (rn : RawAddressData w a N) (c : V) :
    ∃ Y, PrivateMix w a i c M N Y := by
  by_cases ia : i ∈ a
  · obtain ⟨g,gg,read⟩ := codedGraph H (A := el w) (T := fun S => sub S w)
      ⟨w,fun _ => Iff.rfl⟩ (fun m S => ∀ t, t ∈ S ↔ t ∈ w ∧
        ((Incident c t ∧ LinkBit M i m t) ∨ (¬ Incident c t ∧ LinkBit N i m t)))
      (.all (iffF (.mem 0 1) (both (.mem 0 3)
        (alt (both (incidentF 4 0) (linkBitF 5 7 2 0))
          (both (.imp (incidentF 4 0) .bot) (linkBitF 6 7 2 0))))))
      (push w (push c (push M (push N fun _ => i))))
      (by intros; simp only [sat,iffS,andS,orS,incidentS,linkBitS,Not,push]) (by
        intro m _
        obtain ⟨S,eq⟩ := sep H w (fun t =>
          (Incident c t ∧ LinkBit M i m t) ∨ (¬ Incident c t ∧ LinkBit N i m t))
          (alt (both (incidentF 1 0) (linkBitF 2 4 5 0))
            (both (.imp (incidentF 1 0) .bot) (linkBitF 3 4 5 0)))
          (push c (push M (push N (push i fun _ => m))))
          (by intro; simp only [sat,andS,orS,incidentS,linkBitS,Not,push])
        exact ⟨S,fun t ts => ((eq t).mp ts).1,fun T =>
          ⟨fun h => ext H fun t => (h t).trans (eq t).symm,fun h => h.symm ▸ eq⟩⟩)
    have fit : EntryFits w i g := ⟨fun v => (v k (succMem ki)).elim,fun _ => gg,
      fun h => (h.2 ⟨k,ki⟩).elim⟩
    obtain ⟨Y,make⟩ := changeAtExists H rm.family i g
    have ch := (make Y).mpr rfl
    have ry := changeAtTyped rm fit ch
    have yg := (ch.2 i g).mpr ⟨ia,.inl ⟨rfl,rfl⟩⟩
    refine ⟨Y,ry,fun _ ne => ch.elsewhere rm ne,?_⟩
    intro m t mw tw
    obtain ⟨S,ms⟩ := total gg mw
    have cell : LinkBit Y i m t ↔ t ∈ S := by
      refine ⟨?_,fun ts => ⟨S,⟨g,yg,ms⟩,ts⟩⟩
      rintro ⟨T,mt,tt⟩
      exact ry.cellUnique mt ⟨g,yg,ms⟩ ▸ tt
    rw [cell,((read _ _).mp ms).2 t]
    constructor <;> intro h <;> simp [tw,h]
  exact ⟨M,rm,fun _ _ _ => Iff.rfl,fun m t _ _ =>
    ⟨fun _ => Iff.rfl,fun _ => iff_of_false (missingLink rm ia m t) (missingLink rn ia m t)⟩⟩

theorem PrivateMix.near (bank : ColumnBank w a I z o e B) (ki : succ k i)
    (rm : RawAddressData w a M) (rn : RawAddressData w a N)
    (rm' : RawAddressData w a M') (rn' : RawAddressData w a N')
    (mix : PrivateMix w a i c M N Y) (mix' : PrivateMix w a i c M' N' Y')
    (left : Near w I z o B d M M') (right : Near w I z o B d N N') :
    Near w I z o B d Y Y' := by
  intro q r m t x y qd pos mx my
  by_cases ri : r = i
  · subst r
    obtain ⟨_,_,mw,tw⟩ := pos.extent bank
    have l := mix.2.2 m t mw tw
    have r' := mix'.2.2 m t mw tw
    have same : LinkBit Y i m t ↔ LinkBit Y' i m t := by
      by_cases h : Incident c t
      · exact (l.1 h).trans ((left.keepsLink rm rm' bank ki qd pos).trans (r'.1 h).symm)
      exact (l.2 h).trans ((right.keepsLink rn rn' bank ki qd pos).trans (r'.2 h).symm)
    refine ⟨(succBit ki x t).trans (Iff.trans ?_ (succBit ki y t).symm),
      fun li => (li.2 ⟨k,ki⟩).elim⟩
    constructor
    · intro tx
      obtain ⟨v,mv,tv⟩ := same.mp ⟨x,mx,tx⟩
      exact mix'.1.cellUnique mv my ▸ tv
    intro ty
    obtain ⟨v,mv,tv⟩ := same.mpr ⟨y,my,ty⟩
    exact mix.1.cellUnique mv mx ▸ tv
  exact left _ _ _ _ _ _ qd pos ((relReplace (mix.2.1 _ ri) _ _).mpr mx)
    ((relReplace (mix'.2.1 _ ri) _ _).mpr my)

theorem PrivateMix.lockedRows (H : ZF V) (ki : succ k i)
    (rm : RawAddressData w a M) (mix : PrivateMix w a i c M N Y) :
    LockedRows k i c M Y := by
  have ne : k ≠ i := by intro eq; subst k; exact noSelfMem H _ (succMem ki)
  refine ⟨fun r rk => mix.2.1 r (fun eq => asymm H (succMem ki) (eq ▸ rk)),
    fun t x _ => relReplace (mix.2.1 _ ne) t x,?_⟩
  intro m t inc
  have types {D : V} (rd : RawAddressData w a D) (h : LinkBit D i m t) : m ∈ w ∧ t ∈ w := by
    obtain ⟨x,⟨f,df,mx⟩,tx⟩ := h
    have ok := typed (rd.successor _ _ _ df ki) mx
    exact ⟨ok.1,ok.2 _ tx⟩
  by_cases h : m ∈ w ∧ t ∈ w
  · exact ((mix.2.2 m t h.1 h.2).1 inc).symm
  exact iff_of_false (fun l => h (types rm l)) (fun l => h (types mix.1 l))

theorem PrivateMix.typedPair (H : ZF V) (ki : succ k i) (ij : succ i j)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (seed : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ A M)
    (mix : PrivateMix w a i c₀ M N Y) :
    TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ A Y := by
  obtain ⟨low,share,left,right,cross,extra,top⟩ := seed
  have ne : k ≠ i := by intro eq; subst k; exact noSelfMem H _ (succMem ki)
  refine ⟨fun r rk f => (low _ rk f).trans
    (mix.2.1 r (fun eq => asymm H (succMem ki) (eq ▸ rk)) f),
    fun m n h x => (share _ _ h x).trans (relReplace (mix.2.1 _ ne) _ _),left,?_,?_,extra,?_⟩
  · rintro m n t ⟨b,mb,nb⟩ ⟨r,rt,rt'⟩
    have tw := (typed mid.common.labels rt).2
    exact ((mix.2.2 m t (typed mid.classes.labels mb).1 tw).1 ⟨r,rt⟩).trans
      ((right _ _ _ ⟨b,mb,nb⟩ ⟨r,rt,rt'⟩).trans
        ((mix.2.2 n t (typed mid.classes.labels nb).1 tw).1 ⟨r,rt⟩).symm)
  · rintro m n r t ⟨b,d,mb,nd,h⟩ ⟨l,lr,lt⟩
    exact (cross _ _ _ _ ⟨b,d,mb,nd,h⟩ ⟨l,lr,lt⟩).trans
      ((mix.2.2 n t (typed mid.classes.labels nd).1 (typed mid.common.labels lt).2).1 ⟨l,lt⟩).symm
  intro m n t gr pair'
  have ji : j ≠ i := by intro eq; subst j; exact noSelfMem H _ (succMem ij)
  have same := mix.2.1 j ji
  simp only [LinkBit,rel,← same]
  exact top _ _ _ gr pair'

#print axioms privateMix
#print axioms PrivateMix.near
#print axioms PrivateMix.lockedRows
#print axioms PrivateMix.typedPair
end IU4102.Native

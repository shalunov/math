import IU4101RichBanks
import IU4101RichPhysical
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4102.Native IU4101CodedForce
universe u
variable {V : Type u} [Membership V V]

/-- A whole word is already decided by a finite condition. Digits are
read at the separate scheduled streams of their own ladder ranks. -/
def WordStamp (L Slots l b h t p : V) : Prop :=
  ∀ n, n ∈ h → ∃ i s d k x, rel L l n i ∧ val Slots i s ∧
    val t n d ∧ val s d k ∧ val p k x ∧ val b n x

def wordStampF (L Slots l b h t p : Nat) : IU4102.F :=
  .all (.imp (.mem 0 (h+1))
    (ex (ex (ex (ex (ex (both (relF (L+6) (l+6) 5 4)
      (both (valF (Slots+6) 4 3) (both (valF (t+6) 5 2)
        (both (valF 3 2 1) (both (valF (p+6) 1 0) (valF (b+6) 5 0))))))))))))

theorem wordStampS (env : Nat → V) (L Slots l b h t p : Nat) :
    sat (wordStampF L Slots l b h t p) env ↔
      WordStamp (env L) (env Slots) (env l) (env b) (env h) (env t) (env p) := by
  simp only [wordStampF,WordStamp,sat,exS,andS,relS,valS,push]

theorem WordStamp.restrict {L Slots l b h t p m u q : V}
    (stamp : WordStamp L Slots l b h t p)
    (mh : sub m h) (pr : past t m u) (pq : sub p q) : WordStamp L Slots l b m u q := by
  intro n nm
  obtain ⟨i,s,d,k,x,ni,is,nd,dk,kx,nx⟩ := stamp n (mh n nm)
  exact ⟨i,s,d,k,x,ni,is,(valPast pr).mpr ⟨nm,nd⟩,dk,valSub pq kx,nx⟩

def StampExtension (w L Slots l b h P p : V) : Prop :=
  ∃ q t, q ∈ P ∧ sub p q ∧ maps t h w ∧ WordStamp L Slots l b h t q

def stampExtensionF (w L Slots l b h P p : Nat) : IU4102.F :=
  ex (ex (both (.mem 1 (P+2)) (both (subF (p+2) 1)
    (both (mapsF 0 (h+2) (w+2))
      (wordStampF (L+2) (Slots+2) (l+2) (b+2) (h+2) 0 1)))))

theorem stampExtensionS (env : Nat → V) (w L Slots l b h P p : Nat) :
    sat (stampExtensionF w L Slots l b h P p) env ↔
      StampExtension (env w) (env L) (env Slots) (env l) (env b) (env h) (env P) (env p) := by
  simp only [stampExtensionF,StampExtension,exS,andS,sat,subS,mapsS,wordStampS,push]

/-- The two clauses produced by the previously constructed typed bank
forcing. -/
structure BankDensity (Banks Slots P G : V) : Prop where
  order : ∀ p q, Below G p q ↔ p ∈ P ∧ q ∈ P ∧ sub q p
  hits : ∀ i h B x, val Slots i h → val Banks i B → x ∈ B →
    ∃ D, Dense P G D ∧ ∀ q, q ∈ D ↔ q ∈ P ∧ ∃ j n, val h j n ∧ val q n x

theorem BankDensity.append (H : ZF V)
    {w I L Banks Slots l b h m t p P G i C x : V}
    (slots : graph Slots (el I) (fun s => maps s w w))
    (density : BankDensity Banks Slots P G) (pp : p ∈ P)
    (tm : maps t h w) (stamp : WordStamp L Slots l b h t p)
    (sh : succ h m) (ih : i ∈ I) (hi : rel L l h i)
    (ic : val Banks i C) (hx : val b h x) (xc : x ∈ C) :
    ∃ q u d, q ∈ P ∧ sub p q ∧ maps u m w ∧ appendAt t h d u ∧
      WordStamp L Slots l b m u q := by
  obtain ⟨s,is⟩ := total slots ih
  obtain ⟨D,dense,rd⟩ := density.hits i s C x is ic xc
  obtain ⟨q,qp,below,qd⟩ := dense p pp
  have pq := ((density.order q p).mp below).2.2
  obtain ⟨_,d,k,dk,kx⟩ := (rd q).mp qd
  obtain ⟨u,ap⟩ := appendExists H t h d
  have dw := (typed (typed slots is).2 dk).1
  refine ⟨q,u,d,qp,pq,appendMaps H tm sh dw ap,ap,?_⟩
  intro n nm
  rcases (sh n).mp nm with nh|rfl
  · obtain ⟨j,r,e,z,y,nj,jr,ne,ez,zy,ny⟩ := stamp n nh
    exact ⟨j,r,e,z,y,nj,jr,(appendRead H ap).mpr (.inl ne),ez,valSub pq zy,ny⟩
  · exact ⟨i,s,d,k,x,hi,is,(appendRead H ap).mpr (.inr ⟨rfl,rfl⟩),dk,kx,hx⟩

/-- The induction takes place on an internal set of failures. No
external finiteness of a physical address is needed. -/
theorem BankDensity.word (H : ZF V)
    {w I L Banks Slots l b h P G p : V}
    (hw : omega w) (slots : graph Slots (el I) (fun s => maps s w w))
    (density : BankDensity Banks Slots P G)
    (requests : ∀ n, n ∈ h → ∃ i C x, i ∈ I ∧ rel L l n i ∧
      val Banks i C ∧ val b n x ∧ x ∈ C)
    (how : h ∈ w) (pp : p ∈ P) : StampExtension w L Slots l b h P p := by
  obtain ⟨Bad,bad⟩ := sep H w (fun j => (j ∈ h ∨ j = h) ∧
      ¬ StampExtension w L Slots l b j P p)
    (both (alt (.mem 0 1) (.eq 0 1)) (.imp (stampExtensionF 2 3 4 5 6 0 7 8) .bot))
    (push h (push w (push L (push Slots (push l (push b (push P fun _ => p)))))))
    (by intros; simp only [andS,orS,sat,stampExtensionS,push])
  apply Classical.byContradiction
  intro no
  obtain ⟨j,jBad,minimal⟩ := H.2.1 Bad (fun e => e h ((bad h).mpr ⟨how,.inr rfl,no⟩))
  obtain ⟨jw,jh,fail⟩ := (bad j).mp jBad
  apply fail
  rcases natCases H hw j jw with z|⟨n,nw,sn⟩
  · obtain ⟨t,tm,_⟩ := IU4101.constantGraph (A := el j) (B := el w) H
      ⟨j,fun _ => Iff.rfl⟩ (c := j) jw
    exact ⟨p,t,pp,(fun _ h' => h'),tm,fun n nj => (z n nj).elim⟩
  have nh : n ∈ h := by
    rcases jh with lt|eq
    · exact (ordMember (omegaOrd H hw) how).1 j lt n (succMem sn)
    · exact eq ▸ succMem sn
  have prev : StampExtension w L Slots l b n P p :=
    Classical.byContradiction (fun e => minimal n (succMem sn) ((bad n).mpr ⟨nw,.inl nh,e⟩))
  obtain ⟨q,t,qp,pq,tm,st⟩ := prev
  obtain ⟨i,C,x,ii,ni,ic,nx,xc⟩ := requests n nh
  obtain ⟨r,u,_,rp,qr,um,_,us⟩ := density.append H slots qp tm st sn ii ni ic nx xc
  exact ⟨r,u,rp,(fun v vp => qr v (pq v vp)),um,us⟩

theorem BankDensity.dense_word (H : ZF V)
    {w I L Banks Slots l b h P G : V}
    (hw : omega w) (slots : graph Slots (el I) (fun s => maps s w w))
    (density : BankDensity Banks Slots P G)
    (requests : ∀ n, n ∈ h → ∃ i C x, i ∈ I ∧ rel L l n i ∧
      val Banks i C ∧ val b n x ∧ x ∈ C)
    (how : h ∈ w) :
    ∃ D, Dense P G D ∧ ∀ q, q ∈ D ↔
      q ∈ P ∧ ∃ t, maps t h w ∧ WordStamp L Slots l b h t q := by
  obtain ⟨D,rd⟩ := sep H P (fun q => ∃ t, maps t h w ∧ WordStamp L Slots l b h t q)
    (ex (both (mapsF 0 2 3) (wordStampF 4 5 6 7 2 0 1)))
    (push h (push w (push L (push Slots (push l fun _ => b)))))
    (by intros; simp only [exS,andS,mapsS,wordStampS,push])
  refine ⟨D,?_,rd⟩
  intro p pp
  obtain ⟨q,t,qp,pq,tm,st⟩ := density.word H hw slots requests how pp
  exact ⟨q,qp,(density.order q p).mpr ⟨qp,pp,pq⟩,(rd q).mpr ⟨qp,t,tm,st⟩⟩

/-- Every internally finite prefix of every independent ground product
can be demanded, with the entire prefix synchronized in one condition. -/
theorem BankDensity.dense_prefix (H : ZF V)
    {w a I L Banks Slots l b h P G : V}
    (hw : omega w) (space : SpacedLadders w a L) (la : l ∈ a) (liml : lim l)
    (bs : fam Banks (el I)) (slots : graph Slots (el I) (fun s => maps s w w))
    (density : BankDensity Banks Slots P G)
    (path : GroundProductPoint L l Banks w b) (how : h ∈ w) :
    ∃ D, Dense P G D ∧ ∀ q, q ∈ D ↔
      q ∈ P ∧ ∃ t, maps t h w ∧ WordStamp L Slots l b h t q := by
  apply density.dense_word H hw slots _ how
  intro n nh
  have nw := (omegaOrd H hw).1 h how n nh
  obtain ⟨i,ni⟩ := (space.omegaSlots l la liml n).mpr nw
  obtain ⟨x,nx⟩ := total path.1 nw
  obtain ⟨C,ic,xc⟩ := path.2 n i x ni nx
  exact ⟨i,C,x,(typed bs ic).1,ni,ic,nx,xc⟩

end IU4101InternalCollapse

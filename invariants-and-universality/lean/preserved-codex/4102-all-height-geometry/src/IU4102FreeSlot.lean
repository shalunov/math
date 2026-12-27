import IU4102FreePathRead
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def FreeSlot (a L W i k d : V) : Prop :=
  ((¬ ∃ l n, AddressIndex a L i l n) ∧ k = d) ∨
    ∃ l n e t, AddressIndex a L i l n ∧ val W i e ∧ val e t k ∧ val t n d

def freeSlotF (a L W i k d : Nat) : F :=
  alt (both (.imp (ex (ex (addressIndexF (a+2) (L+2) (i+2) 1 0))) .bot) (.eq k d))
    (ex (ex (ex (ex (both (addressIndexF (a+4) (L+4) (i+4) 3 2)
      (both (valF (W+4) (i+4) 1) (both (valF 1 0 (k+4)) (valF 0 2 (d+4)))))))))

theorem freeSlotS (s : Nat → V) (a L W i k d : Nat) :
    sat (freeSlotF a L W i k d) s ↔
      FreeSlot (s a) (s L) (s W) (s i) (s k) (s d) := by
  simp only [freeSlotF,FreeSlot,orS,andS,exS,addressIndexS,valS,sat,Not,push]

theorem freeSlotPlain {a L W i k d : V} (plain : ¬ ∃ l n, AddressIndex a L i l n) :
    FreeSlot a L W i k d ↔ k = d :=
  ⟨fun s => (s.resolve_right (fun ⟨l,n,_,_,h,_⟩ => plain ⟨l,n,h⟩)).2,fun e => .inl ⟨plain,e⟩⟩

theorem freeSlotOrigin {w a L W i U D k v : V}
    (ph : PhysicalMaskAt w a L W i U D) (kv : val D k v) :
    ∃ d, FreeSlot a L W i k d ∧ val U d v := by
  rcases ph with ⟨l,n,b,ix,ib,m⟩|⟨none,rfl⟩
  · obtain ⟨_,t,d,tk,nd,dv⟩ := (m.2 k v).mp kv
    exact ⟨d,.inr ⟨l,n,b,t,ix,ib,tk,nd⟩,dv⟩
  · exact ⟨k,.inl ⟨none,rfl⟩,kv⟩

theorem freeSlotUnique {w a L W i k d d' : V}
    (hw : omega w) (lad : ladder w a L) (sp : SpacedLadders w a L)
    (wd : PhysicalWordBijections w a L W)
    (s : FreeSlot a L W i k d) (s' : FreeSlot a L W i k d') : d = d' := by
  rcases s with ⟨none,e⟩|⟨l,n,b,t,⟨la,ni⟩,ib,tk,nd⟩
  · exact e.symm.trans ((freeSlotPlain none).mp s')
  rcases s' with ⟨none,_⟩|⟨l',n',b',t',⟨la',ni'⟩,ib',tk',nd'⟩
  · exact (none ⟨l,n,la,ni⟩).elim
  have ll : lim l := by
    obtain ⟨_,lv,_⟩ := ni
    exact (typed lad.1 lv).1.2
  obtain ⟨ell,_,se⟩ := hw.1.2 n ((sp.omegaSlots l la ll n).mp ⟨i,ni⟩)
  obtain ⟨b₀,ib₀,gb,_,inj'⟩ := wd.slots l n i ell la ni se
  have eb := wd.distinct i b b₀ ib ib₀
  have eb' := wd.distinct i b' b₀ ib' ib₀
  have en := (sp.noOverlap l' l n' n i la' la ni' ni).2
  subst b; subst b'; subst n'
  have et := inj' t' t k tk' tk
  subst t'
  exact unique (typed gb tk).1 nd nd'

theorem freeSlotWord {w a L W i k d : V}
    (hw : omega w) (lad : ladder w a L) (sp : SpacedLadders w a L)
    (wd : PhysicalWordBijections w a L W)
    (kw : k ∈ w) (s : FreeSlot a L W i k d) : d ∈ w := by
  rcases s with ⟨_,rfl⟩|⟨l,n,b,t,⟨la,ni⟩,ib,tk,nd⟩
  · exact kw
  have ll : lim l := by
    obtain ⟨_,lv,_⟩ := ni
    exact (typed lad.1 lv).1.2
  obtain ⟨ell,_,se⟩ := hw.1.2 n ((sp.omegaSlots l la ll n).mp ⟨i,ni⟩)
  obtain ⟨b₀,ib₀,gb,_,_⟩ := wd.slots l n i ell la ni se
  have eb := wd.distinct i b b₀ ib ib₀
  subst b
  exact (typed (typed gb tk).1 nd).2

theorem freeSlotTotal {w a L W i k : V}
    (hw : omega w) (lad : ladder w a L) (sp : SpacedLadders w a L)
    (wd : PhysicalWordBijections w a L W) (kw : k ∈ w) : ∃ d, FreeSlot a L W i k d := by
  by_cases at' : ∃ l n, AddressIndex a L i l n
  · obtain ⟨l,n,la,ni⟩ := at'
    have ll : lim l := by
      obtain ⟨_,lv,_⟩ := ni
      exact (typed lad.1 lv).1.2
    obtain ⟨ell,_,se⟩ := hw.1.2 n ((sp.omegaSlots l la ll n).mp ⟨i,ni⟩)
    obtain ⟨b,ib,gb,on',_⟩ := wd.slots l n i ell la ni se
    obtain ⟨t,tk⟩ := on' k kw
    obtain ⟨d,nd⟩ := total (typed gb tk).1 (succMem se)
    exact ⟨d,.inr ⟨l,n,b,t,⟨la,ni⟩,ib,tk,nd⟩⟩
  · exact ⟨k,.inl ⟨at',rfl⟩⟩

theorem fixedSlotUnderParent (H : ZF V)
    {w a L C E Q W P A G K M i j R S k d : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (b : FixedHardware w a L C E W P A G K M) (ia : i ∈ a) (sj : succ j i)
    (pr : ReadPast w C i R) (ps : ReadPast w C i S)
    (matches' : ∀ r f g, val R r f → val S r g → hit E r f g)
    (kw : k ∈ w) (dw : d ∈ w) :
    ∃ l, l ∈ w ∧ FreeSlot a L W i l d ∧ ∀ p, val P i p → ParentKernel E p R S k l := by
  obtain ⟨U,gU,eU⟩ := idGraph (A := el w) (B := fun t => sub t w) H
    ⟨w,fun _ => Iff.rfl⟩ (omegaOrd H hw).1
  obtain ⟨D,_,eD⟩ := actualPhysicalMaskAt H hw lad b.spaced b.words ia sj gU
  have ph := (eD D).mpr rfl
  obtain ⟨l,lw,ld,par⟩ := maskAtMatchingParent H hw ha lad tw b ia sj pr ps matches' ph kw dw
    ((eU d d).mpr ⟨dw,rfl⟩)
  obtain ⟨j,sl,jd⟩ := freeSlotOrigin ph ld
  exact ⟨l,lw,((eU j d).mp jd).2.symm ▸ sl,par⟩

end IU4102.Native

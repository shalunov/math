import IU4102ObserverCoordinates
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A U X E R a C g f t B Y Z F₀ θ I o : V}

def PairedStreamDigit (I z o x y n m : V) : Prop :=
  ∃ t u v, val I t m ∧ val x n u ∧ val y n v ∧ val t z u ∧ val t o v

def pairedStreamDigitF (I z o x y n m : Nat) : F :=
  ex (ex (ex (both (valF (I+3) 2 (m+3)) (both (valF (x+3) (n+3) 1)
    (both (valF (y+3) (n+3) 0) (both (valF 2 (z+3) 1) (valF 2 (o+3) 0)))))))

theorem pairedStreamDigitS (s : Nat → V) (I z o x y n m : Nat) :
    sat (pairedStreamDigitF I z o x y n m) s ↔
      PairedStreamDigit (s I) (s z) (s o) (s x) (s y) (s n) (s m) := by
  simp only [pairedStreamDigitF,PairedStreamDigit,exS,andS,valS,push]

theorem BlockBank.pack (H : ZF V) (bank : BlockBank w I b)
    (zz : void z) (zo : succ z o) (ob : succ o b)
    (gx : maps x w w) (gy : maps y w w) :
    ∃ r, maps r w w ∧ ∀ n m, val r n m → PairedStreamDigit I z o x y n m := by
  obtain ⟨r,gr,e⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (PairedStreamDigit I z o x y) (pairedStreamDigitF 2 3 4 5 6 1 0)
    (push I (push z (push o (push x (fun _ => y))))) (by intros; simp only [pairedStreamDigitS,push])
    (by
      intro n nw
      obtain ⟨u,nu⟩ := total gx nw
      obtain ⟨v,nv⟩ := total gy nw
      obtain ⟨h,gh,eh⟩ := constantGraph (A := el o) (B := el w) H ⟨o,fun _ => Iff.rfl⟩ (typed gx nu).2
      obtain ⟨t,ap⟩ := appendExists H h o v
      have gt := appendMaps H gh ob (typed gy nv).2 ap
      have zu : val t z u := (appendRead H ap).mpr (.inl ((eh z u).mpr ⟨succMem zo,rfl⟩))
      have ov : val t o v := (appendRead H ap).mpr (.inr ⟨rfl,rfl⟩)
      obtain ⟨m,tm⟩ := total bank.table gt
      refine ⟨m,(typed bank.table tm).2,fun m' =>
        ⟨?_,fun eq => ⟨t,u,v,eq.symm ▸ tm,nu,nv,zu,ov⟩⟩⟩
      rintro ⟨s,u',v',sm,nu',nv',zu',ov'⟩
      have eu := IU4103.unique gx nu' nu
      have ev := IU4103.unique gy nv' nv
      subst u'; subst v'
      have et := twoWordUnique H zz zo ob (typed bank.table sm).1 gt zu' ov' zu ov
      subst s
      exact IU4103.unique bank.table sm tm)
  exact ⟨r,gr,fun n m nm => ((e n m).mp nm).2⟩

theorem matchDigits (H : ZF V) (gx : maps x w w) (gy : maps y w w)
    (both' : ∀ n, n ∈ w → ∃ v, val x n v ∧ val y n v) : x = y := by
  apply graphValUnique H gx gy
  intro n u
  by_cases nw : n ∈ w
  · obtain ⟨v,nx,ny⟩ := both' n nw
    exact ⟨fun h => (unique gx nx h) ▸ ny,fun h => (unique gy ny h) ▸ nx⟩
  · exact ⟨fun h => (nw (typed gx h).1).elim,fun h => (nw (typed gy h).1).elim⟩

theorem actualStreamProduct (H : ZF V) (hw : omega w) (ad : AD w) :
    ∃ p q, StreamProduct w p q := by
  obtain ⟨z,zw,zz⟩ := hw.1.1
  obtain ⟨o,ow,zo⟩ := hw.1.2 z zw
  obtain ⟨b,bw,ob⟩ := hw.1.2 o ow
  obtain ⟨J,gJ,injJ⟩ := historyIndex H hw ad
  obtain ⟨I,gI,injI,onI,_⟩ := canonicalWordSlotsExists H bw (fun e => e o (succMem ob)) gJ injJ
  have bank : BlockBank w I b := ⟨gI,injI,onI⟩
  have zb := (ob z).mpr (.inl (succMem zo))
  obtain ⟨p,gp,rp⟩ := bank.read H zb
  obtain ⟨q,gq,rq⟩ := bank.read H (succMem ob)
  refine ⟨p,q,gp,gq,?_,?_⟩
  · intro x y gx gy
    obtain ⟨r,gr,read⟩ := bank.pack H zz zo ob gx gy
    obtain ⟨u,ru⟩ := total gp gr
    obtain ⟨v,rv⟩ := total gq gr
    have eu : u = x := by
      apply matchDigits H (typed gp ru).2 gx
      intro n nw
      obtain ⟨m,nm⟩ := total gr nw
      obtain ⟨t,i,_,tm,ni,_,zi,_⟩ := read n m nm
      exact ⟨i,(rp r u ru n i).mpr ⟨nw,m,t,nm,tm,zi⟩,ni⟩
    have ev : v = y := by
      apply matchDigits H (typed gq rv).2 gy
      intro n nw
      obtain ⟨m,nm⟩ := total gr nw
      obtain ⟨t,_,j,tm,_,nj,_,oj⟩ := read n m nm
      exact ⟨j,(rq r v rv n j).mpr ⟨nw,m,t,nm,tm,oj⟩,nj⟩
    exact ⟨r,eu ▸ ru,ev ▸ rv⟩
  · intro r s x y u v k rx ry su sv kw
    refine ⟨fun e => ⟨coordinatePreserves rp rx su e,coordinatePreserves rq ry sv e⟩,?_⟩
    rintro ⟨xu,yv⟩ n m nk
    have nw := (omegaOrd H hw).1 k kw n nk
    have gr := (typed gp rx).1
    have gs := (typed gp su).1
    obtain ⟨a,na⟩ := total gr nw
    obtain ⟨d,nd⟩ := total gs nw
    obtain ⟨t,ta⟩ := onI a (typed gr na).2
    obtain ⟨t',td⟩ := onI d (typed gs nd).2
    have gt := (typed gI ta).1
    have gt' := (typed gI td).1
    obtain ⟨i,zi⟩ := total gt zb
    obtain ⟨j,oj⟩ := total gt (succMem ob)
    obtain ⟨i',zi'⟩ := total gt' zb
    obtain ⟨j',oj'⟩ := total gt' (succMem ob)
    have ei := unique (typed gp su).2
      ((rp s u su n i').mpr ⟨nw,d,t',nd,td,zi'⟩)
      ((xu n i nk).mp ((rp r x rx n i).mpr ⟨nw,a,t,na,ta,zi⟩))
    have ej := unique (typed gq sv).2
      ((rq s v sv n j').mpr ⟨nw,d,t',nd,td,oj'⟩)
      ((yv n j nk).mp ((rq r y ry n j).mpr ⟨nw,a,t,na,ta,oj⟩))
    subst i'; subst j'
    have et := twoWordUnique H zz zo ob gt' gt zi' oj' zi oj
    subst t'
    have ed := unique gI td ta
    subst d
    exact ⟨fun e => (unique gr na e) ▸ nd,fun e => (unique gs nd e) ▸ na⟩


end IU4102.Native

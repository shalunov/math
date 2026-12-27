import IU4102OffsetHistory
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def NameAt (B N I i D k y : V) : Prop :=
  ∃ J f x p n, val B D J ∧ val J i f ∧ val f k x ∧ pair p i x ∧ val N p n ∧ val I n y

def nameAtF (B N I i D k y : Nat) : F :=
  ex <| ex <| ex <| ex <| ex <| both (valF (B+5) (D+5) 4) <| both (valF 4 (i+5) 3) <|
    both (valF 3 (k+5) 2) <| both (pairF 1 (i+5) 2) <| both (valF (N+5) 1 0) (valF (I+5) 0 (y+5))

theorem nameAtS (s : Nat → V) (B N I i D k y : Nat) :
    sat (nameAtF B N I i D k y) s ↔
      NameAt (s B) (s N) (s I) (s i) (s D) (s k) (s y) := by
  simp only [nameAtF,NameAt,exS,andS,valS,pairS,push]

def NamedSlots (B N I i m : V) : Prop :=
  ∀ D f k x, val m D f → val f k x → NameAt B N I i D k x

def namedSlotsF (B N I i m : Nat) : F :=
  .all <| .all <| .all <| .all <| .imp (valF (m+4) 3 2) <| .imp (valF 2 1 0) <|
    nameAtF (B+4) (N+4) (I+4) (i+4) 3 1 0

theorem namedSlotsS (s : Nat → V) (B N I i m : Nat) :
    sat (namedSlotsF B N I i m) s ↔
      NamedSlots (s B) (s N) (s I) (s i) (s m) := by
  simp only [namedSlotsF,NamedSlots,sat,valS,nameAtS,push]

theorem FixedBank.parseOldName (_H : ZF V)
    {w a L W C E P A G K M X B D J N I i f k x y : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (dj : val B D J) (jf : val J i f) (kx : val f k x)
    (nm : NameAt B N I i D k y) :
    ∃ p n, pair p i x ∧ val N p n ∧ val I n y := by
  obtain ⟨J',f',x',p,n,dj',jf',kx',px,pn,ny⟩ := nm
  have e := unique h.family dj' dj
  subst J'
  have e' := unique ((h.eval D J).mp dj).2.1 jf' jf
  subst f'
  exact ⟨p,n,(unique (h.typedAt dj jf) kx' kx) ▸ px,pn,ny⟩

structure OldNames (w a C E B Z u N I : V) : Prop where
  indicators : graph I (el w) (fun x => graph x (el w) Bits)
  distinct : inj I
  cover : ∀ i D J f k x, i ∈ u → D ∈ Z → val B D J → val J i f → val f k x →
    ∃ p n, pair p i x ∧ val N p n ∧ n ∈ w
  kernel : ∀ i x y p q n m, pair p i x → pair q i y → val N p n → val N q m →
    (n = m ↔ rel E i x y)
  below : u ∈ a
  present : ∀ D, D ∈ Z → ∃ J, val B D J

theorem FixedDiagram.oldNames (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O Z u : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ua : u ∈ a) (cl : cls (el X) (meet R u) Z) :
    ∃ N I, OldNames w a C E B Z u N I := by
  obtain ⟨z,zw,zz⟩ := hw.1.1
  obtain ⟨o,_,so⟩ := hw.1.2 z zw
  obtain ⟨I,gi,ii⟩ := binaryIndicators H w z o zz so
  obtain ⟨D₀,d₀,ed⟩ := cl
  obtain ⟨J₀,j₀⟩ := total h.family d₀
  obtain ⟨N,gN,cover,ker⟩ := wholePrefixDictionary H hw ha lad tw h.family h.eval
    (fun _ _ => h.cut (ha.1 u ua)) (.inl ua) j₀
  refine ⟨N,I,gi,ii,?_,ker,ua,fun D dz => total h.family ((ed D).mp dz).1⟩
  intro i D J f k x iu dz dj jf kx
  obtain ⟨dx,dd⟩ := (ed D).mp dz
  obtain ⟨p,n,px,pn⟩ := cover D J i f k x dx dd dj iu jf kx
  exact ⟨p,n,px,pn,(typed gN pn).2⟩

theorem FixedBank.nameOldSlots (H : ZF V)
    {w a L W C E Q P A G K M X B Z u N I i b : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (names : OldNames w a C E B Z u N I) (iu : i ∈ u) (tb : tail u i b) :
    ∃ m, SlotMap w Z C b m ∧ Aligned B E i b m ∧
      ∀ n, SlotMap w Z C b n → (NamedSlots B N I i n ↔ n = m) := by
  have ia := ha.1 u names.below i iu
  have zb := reverseTail ((ordMember ha names.below).1 i iu) tb
  have ba := leTrans ha (lengthLe H (ordMember ha ia) tb) (.inl ia)
  have valAt (D k : V) (dz : D ∈ Z) (kw : k ∈ w) :
      ∃ y, row C b y ∧ ∀ z, NameAt B N I i D k z ↔ z = y := by
    obtain ⟨J,dj⟩ := names.present D dz
    obtain ⟨f,jf⟩ := total ((h.eval D J).mp dj).2.1 ia
    obtain ⟨x,kx⟩ := total (h.typedAt dj jf) kw
    obtain ⟨p,n,px,pn,nw⟩ := names.cover i D J f k x iu dz dj jf kx
    obtain ⟨y,ny⟩ := total names.indicators nw
    refine ⟨y,(zeroCode tw ba zb).mpr (typed names.indicators ny).2,
      fun z => ⟨?_,fun e => ⟨J,f,x,p,n,dj,jf,kx,px,pn,e.symm ▸ ny⟩⟩⟩
    intro nm
    obtain ⟨q,r,qx,qr,rz⟩ := h.parseOldName H dj jf kx nm
    have eq := (names.kernel i x x q p r n qx px qr pn).mpr
      ((towerEquiv H tw lad ha (.inl ia)).1 x (typed (h.typedAt dj jf) kx).2)
    exact unique names.indicators (eq ▸ rz) ny
  obtain ⟨m,gm,em⟩ := codedBank (Z := Z) (w := w) H (NameAt B N I i)
    (nameAtF 3 4 5 6 2 1 0) (push B (push N (push I fun _ => i)))
    (by intros; simp only [nameAtS,push]) valAt
  refine ⟨m,gm,?_,fun n gn => ⟨?_,fun e => e.symm ▸ em⟩⟩
  · intro D U J T f g r s k l x y p q dj ut jf tg dr us kx ly kp lq
    obtain ⟨v,t,vx,vt,tp⟩ := h.parseOldName H dj jf kx (em D r k p dr kp)
    obtain ⟨v',t',vy,vt',tq⟩ := h.parseOldName H ut tg ly (em U s l q us lq)
    refine (names.kernel i x y v v' t t' vx vy vt vt').symm.trans (Iff.trans ?_ (rankZeroEquality H tw ba zb).symm)
    exact ⟨fun e => ⟨(typed (typed gm dr).2 kp).2,(typed (typed gm us).2 lq).2,
      unique names.indicators (e ▸ tp) tq⟩,fun e => names.distinct t t' q (e.2.2 ▸ tp) tq⟩
  · intro en
    apply sameSlots H gn gm
    intro D f g k x y df dg kx ky
    obtain ⟨_,_,e⟩ := valAt D k (typed gn df).1 (typed (typed gn df).2 kx).1
    exact ((e x).mp (en D f k x df kx)).trans ((e y).mp (em D g k y dg ky)).symm

end IU4102.Native

import IU4102LimitRankPacking
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def OccupiedSlot (I K k : V) : Prop := ∃ i n, val I i n ∧ val K n k

def occupiedSlotF (I K k : Nat) : F :=
  ex (ex (both (valF (I+2) 1 0) (valF (K+2) 0 (k+2))))

theorem occupiedSlotS (s : Nat → V) (I K k : Nat) :
    sat (occupiedSlotF I K k) s ↔ OccupiedSlot (s I) (s K) (s k) := by
  simp only [occupiedSlotF,OccupiedSlot,exS,andS,valS,push]

def PackedDigit (L a I K A M J k y : V) : Prop :=
  ∃ r, rel L a k r ∧
    ((¬ OccupiedSlot I K k) ∧ val A r y ∨
      ∃ i n t f p, val I i n ∧ val K n k ∧ succ i t ∧
        val J i f ∧ TagTuple p t r f ∧ val M p y)

def packedDigitF (L a I K A M J k y : Nat) : F :=
  ex <| both (relF (L+1) (a+1) (k+1) 0) <|
    alt (both (.imp (occupiedSlotF (I+1) (K+1) (k+1)) .bot) (valF (A+1) 0 (y+1))) <|
      ex <| ex <| ex <| ex <| ex <| both (valF (I+6) 4 3) <| both (valF (K+6) 3 (k+6)) <|
      both (succF 4 2) <| both (valF (J+6) 4 1) <| both (tagTupleF 0 2 5 1) (valF (M+6) 0 (y+6))

theorem packedDigitS (s : Nat → V) (L a I K A M J k y : Nat) :
    sat (packedDigitF L a I K A M J k y) s ↔ PackedDigit
      (s L) (s a) (s I) (s K) (s A) (s M) (s J) (s k) (s y) := by
  simp only [packedDigitF,PackedDigit,exS,andS,orS,relS,sat,occupiedSlotS,valS,succS,tagTupleS,push,Not]

def PackedLimitCode (w L a I K A M J f : V) : Prop :=
  fam f (el w) ∧ ∀ k y, val f k y ↔ k ∈ w ∧ PackedDigit L a I K A M J k y

def packedLimitCodeF (w L a I K A M J f : Nat) : F :=
  both (rankFamF w f) <| .all <| .all <| iffF (valF (f+2) 1 0)
    (both (.mem 1 (w+2)) (packedDigitF (L+2) (a+2) (I+2) (K+2) (A+2) (M+2) (J+2) 1 0))

theorem packedLimitCodeS (s : Nat → V) (w L a I K A M J f : Nat) :
    sat (packedLimitCodeF w L a I K A M J f) s ↔ PackedLimitCode
      (s w) (s L) (s a) (s I) (s K) (s A) (s M) (s J) (s f) := by
  simp only [packedLimitCodeF,PackedLimitCode,andS,rankFamS,sat,iffS,valS,packedDigitS,push]

theorem packedItemRead {w a L A C M p t r f y : V}
    (em : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (hp : TagTuple p t r f) (py : val M p y) :
    LiftRecord C a p ∧ LiftOutput w L A t f r y := by
  obtain ⟨bound,s,i,x,hx,hy⟩ := (em p y).mp py
  obtain ⟨rfl,rfl,rfl⟩ := tupleInj hp hx
  exact ⟨bound,hy⟩

theorem packedDigitExists (H : ZF V) {w a L C E Q I K A M J k : V}
    (hw : omega w) (ha : ord a) (_la : lim a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (dom : ∀ k, LadderDomain L a k ↔ k ∈ w)
    (hI : maps I a w) (ii : inj I) (ik : inj K)
    (high : ∀ i n k, val I i n → val K n k → ∃ t r, succ i t ∧ rel L a k r ∧ le t r)
    (hA : fam A (fun r => le r a)) (typeA : ∀ r z, val A r z → row C r z)
    (hM : fam M (LiftRecord C a)) (em : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (hJ : fam J (el a)) (good : ∀ i f, val J i f → RankedRoster w C i f) (kw : k ∈ w) :
    ∃ r y, rel L a k r ∧ row C r y ∧ ∀ z, PackedDigit L a I K A M J k z ↔ z = y := by
  by_cases on : OccupiedSlot I K k
  · obtain ⟨i,n,in',nk⟩ := on
    obtain ⟨t,r,s,kr,tr⟩ := high i n k in' nk
    have ra : le r a := .inl (ladderRankBelow lad kr)
    obtain ⟨f,if'⟩ := total hJ (typed hI in').1
    have cf := (successorDiagramRow H tw (leTrans ha tr ra) s f).mpr (good i f if')
    obtain ⟨p,p'⟩ := tupleExists H t r f
    obtain ⟨y,py⟩ := total hM ⟨t,r,f,tr,ra,cf,p'⟩
    have fy := (packedItemRead em p' py).2
    have cy := (liftOutputCorrect H hw ha lad tw hA typeA tr ra cf cf fy fy).1
    refine ⟨r,y,kr,cy,fun z => ⟨?_,fun e => ⟨r,kr,.inr ⟨i,n,t,f,p,in',nk,s,if',p',e.symm ▸ py⟩⟩⟩⟩
    rintro ⟨r',kr',⟨no,_⟩|⟨i',n',t',f',q,in'',nk',s',if'',q',qz⟩⟩
    · exact (no ⟨i,n,in',nk⟩).elim
    · have rq := ladderRankUnique lad kr' kr
      have nq := ik n' n k nk' nk
      subst r'; subst n'
      have iq := ii i' i n in'' in'
      subst i'
      have tq := succEq H s' s
      have fq := unique hJ if'' if'
      subst t'; subst f'
      have e := tupleEq H q' p'
      subst q
      exact unique hM qz py
  · obtain ⟨r,kr⟩ := (dom k).mpr kw
    obtain ⟨y,ry⟩ := total hA (.inl (ladderRankBelow lad kr))
    refine ⟨r,y,kr,typeA r y ry,fun z => ⟨?_,fun e => ⟨r,kr,.inl ⟨on,e.symm ▸ ry⟩⟩⟩⟩
    rintro ⟨r',kr',⟨_,rz⟩|⟨i,n,_,_,_,in',nk,_,_,_,_⟩⟩
    · exact unique hA ((ladderRankUnique lad kr' kr) ▸ rz) ry
    · exact (on ⟨i,n,in',nk⟩).elim

theorem packedLimitCodeExists (H : ZF V) {w a L C E Q I K A M J : V}
    (hw : omega w) (ha : ord a) (la : lim a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (dom : ∀ k, LadderDomain L a k ↔ k ∈ w)
    (hI : maps I a w) (ii : inj I) (ik : inj K)
    (high : ∀ i n k, val I i n → val K n k → ∃ t r, succ i t ∧ rel L a k r ∧ le t r)
    (hA : fam A (fun r => le r a)) (typeA : ∀ r z, val A r z → row C r z)
    (hM : fam M (LiftRecord C a)) (em : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (hJ : fam J (el a)) (good : ∀ i f, val J i f → RankedRoster w C i f) :
    ∃ f, row C a f ∧ ∀ g, PackedLimitCode w L a I K A M J g ↔ g = f := by
  have key (k : V) (kw : k ∈ w) := packedDigitExists (k := k) H hw ha la lad tw dom hI ii ik high hA typeA hM em hJ good kw
  obtain ⟨f,hf,ef⟩ := makeGraph (A := el w) (B := fun _ => True) H ⟨w,fun _ => Iff.rfl⟩ (PackedDigit L a I K A M J)
    (ex (both (pairF 1 2 0) (packedDigitF 3 4 5 6 7 8 9 2 0)))
    (push L (push a (push I (push K (push A (push M fun _ => J))))))
    (by intros; simp only [exS,andS,pairS,packedDigitS,push])
    (fun _ _ _ _ => trivial) (by
      intro k kw
      obtain ⟨_,y,_,_,h⟩ := key k kw
      exact ⟨y,h⟩)
  have e : LadderDomain L a = el w := funext fun k => propext (dom k)
  have cf : row C a f := by
    refine (limitDiagramRow tw (.inr rfl) la f).mpr ⟨e.symm ▸ hf,?_⟩
    intro k i y ki ky
    obtain ⟨r,z,kr,cz,ez⟩ := key k ((ef k y).mp ky).1
    exact (ladderRankUnique lad kr ki) ▸ ((ez y).mp ((ef k y).mp ky).2).symm ▸ cz
  exact ⟨f,cf,fun g => ⟨fun ⟨hg,eg⟩ => graphValUnique H hg hf
    (fun k y => (eg k y).trans (ef k y).symm),fun e' => e'.symm ▸ ⟨hf,ef⟩⟩⟩

end IU4102.Native

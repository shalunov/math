import IU4102OffsetParent
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def OffsetRows (w C b g h i m n c : V) : Prop :=
  ∀ D f k x, val c D f → val f k x → RecodedSlot w C b g h i m n D k x

def offsetRowsF (w C b g h i m n c : Nat) : F :=
  .all <| .all <| .all <| .all <| .imp (valF (c+4) 3 2) <| .imp (valF 2 1 0) <|
    recodedSlotF (w+4) (C+4) (b+4) (g+4) (h+4) (i+4) (m+4) (n+4) 3 1 0

theorem offsetRowsS (s : Nat → V) (w C b g h i m n c : Nat) :
    sat (offsetRowsF w C b g h i m n c) s ↔
      OffsetRows (s w) (s C) (s b) (s g) (s h) (s i) (s m) (s n) (s c) := by
  simp only [offsetRowsF,OffsetRows,sat,valS,recodedSlotS,push]

def OffsetNext (w Z L C A G K P u i T b c : V) : Prop :=
  ∃ j p m n g h, succ j i ∧ val P i p ∧ val T j m ∧ val G b g ∧ val K b h ∧
    SlotMap w Z C b n ∧ OffsetParents w L A u T b p n ∧ OffsetRows w C b g h i m n c

def offsetNextF (w Z L C A G K P u i T b c : Nat) : F :=
  ex <| ex <| ex <| ex <| ex <| ex <| both (succF 5 (i+6)) <|
    both (valF (P+6) (i+6) 4) <| both (valF (T+6) 5 3) <|
    both (valF (G+6) (b+6) 1) <| both (valF (K+6) (b+6) 0) <|
    both (slotMapF (w+6) (Z+6) (C+6) (b+6) 2) <|
    both (offsetParentsF (w+6) (L+6) (A+6) (u+6) (T+6) (b+6) 4 2)
      (offsetRowsF (w+6) (C+6) (b+6) 1 0 (i+6) 3 2 (c+6))

theorem offsetNextS (s : Nat → V) (w Z L C A G K P u i T b c : Nat) :
    sat (offsetNextF w Z L C A G K P u i T b c) s ↔
      OffsetNext (s w) (s Z) (s L) (s C) (s A) (s G) (s K) (s P) (s u) (s i) (s T) (s b) (s c) := by
  simp only [offsetNextF,OffsetNext,exS,andS,succS,valS,slotMapS,offsetParentsS,offsetRowsS,push]

theorem FixedBank.specifiedRung (H : ZF V)
    {w a L W C E P A G K M X B i j p g h' d D J f k x masks : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (ia : i ∈ a) (ji : succ j i) (ip : val P i p)
    (jg : val G j g) (jh : val K j h') (jd : val A j d)
    (dj : val B D J) (is' : val D i masks) (jf : val J i f) (kx : val f k x) :
    ∃ R r, past J i R ∧ val R j r ∧
      AddressSlotOutput w C j M p R masks r g h' d k x := by
  obtain ⟨dx,ev⟩ := (h.eval D J).mp dj
  obtain ⟨R,t,S,r,G',K',A',⟨pr,it,ds,jr,jg',jh',jd',slot⟩⟩ :=
    actualSuccessorRungRead H ia ji ev jf kx
  have et := unique h.layout.parents it ip
  have es := unique ((h.raw D).mp dx).family ds is'
  have eg := unique h.first jg' jg
  have ek := unique h.second jh' jh
  have ea := unique h.defaults jd' jd
  subst t; subst S; subst G'; subst K'; subst A'
  exact ⟨R,r,pr,jr,slot⟩

theorem FixedBank.translateNext (H : ZF V)
    {w a L W C E Q P A G K M X B Z u i T b d : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (hist : OffsetHistory w Z C B E u i T) (zx : sub Z X)
    (ia : i ∈ a) (ui : u ∈ i) (td : tail u i d) (bd : succ b d) :
    ∃ c, SlotMap w Z C d c ∧ Aligned B E i d c ∧
      ∀ c', SlotMap w Z C d c' → (OffsetNext w Z L C A G K P u i T b c' ↔ c' = c) := by
  have oi := ordMember ha ia
  have da := leTrans ha (lengthLe H oi td) (.inl ia)
  have ba : le b a := .inl (subOfLe ha da b (succMem bd))
  obtain ⟨j,ji,tb,_⟩ := removeLastRank H oi ui bd td
  have ja : le j a := .inl (ha.1 i ia j (succMem ji))
  obtain ⟨p,ip⟩ := total h.layout.parents (show i ∈ a ∧ ∃ j, succ j i from ⟨ia,j,ji⟩)
  obtain ⟨m,jm⟩ := total hist.1 (succMem ji)
  obtain ⟨gm,em⟩ := hist.read H jm tb
  obtain ⟨n,gn,en,uniqueN⟩ := h.translateParents H hw ha lad tw hist (ordMember oi ui) ji ip tb ba
  obtain ⟨g,bg⟩ := total h.first ba
  obtain ⟨s,bs⟩ := total h.second ba
  have tag := h.tags b g s bg bs
  obtain ⟨c,gc,ec⟩ := recodeSlots H hw tw h.raw zx ia ji da bd tag gm gn
  refine ⟨c,gc,?_,fun c' gc' => ⟨?_,fun e => e.symm ▸
    (show OffsetNext w Z L C A G K P u i T b c from
      ⟨j,p,m,n,g,s,ji,ip,jm,bg,bs,gn,(uniqueN n gn).mpr rfl,ec⟩)⟩⟩
  · obtain ⟨_,jg⟩ := total h.first ja
    obtain ⟨_,js⟩ := total h.second ja
    obtain ⟨_,jd⟩ := total h.defaults ja
    intro D U J J' f f' F₀ F₁ k l x y v v' dj uj jf jf' dF uF kx ly kv lv
    obtain ⟨S,U₀,o,z,t,is',ku,do',dz,kt,row⟩ := ec D F₀ k v dF kv
    obtain ⟨S',U₁,o',z',t',is'',lu,uo,uz,lt,row'⟩ := ec U F₁ l v' uF lv
    obtain ⟨R,r,pr,jr,xx⟩ := h.specifiedRung H ia ji ip jg js jd dj is' jf kx
    obtain ⟨R',r',ps,jr',yy⟩ := h.specifiedRung H ia ji ip jg js jd uj is'' jf' ly
    have rp := evaluationPast ha ia ((h.eval D J).mp dj).2 pr
    have sp := evaluationPast ha ia ((h.eval U J').mp uj).2 ps
    have gd := ((h.raw D).mp (zx D (typed gc dF).1)).successor i j S is' ji
    have gu := ((h.raw U).mp (zx U (typed gc uF).1)).successor i j S' is'' ji
    have gt := rp.typedRows j r jr
    have gt' := sp.typedRows j r' jr'
    have a₁ := ((valPast pr).mp jr).2
    have a₂ := ((valPast ps).mp jr').2
    have ker := actualSuccessorSlotKernel H hw ha lad tw (.inl ia) ji h.defaults h.codes h.reads
      (h.layout.plan i j p ip ji) rp.family sp.family rp.typedRows sp.typedRows
      (fun r s m n left right => physicalParentRank H lad h.spaced
        ((h.parents i p k r m ip).mp left) ((h.parents i p l s n ip).mp right))
      (h.tags j _ _ jg js) gd gu gt gt' ku lu xx yy
    exact ker.trans (Iff.trans (and_congr (alignedMask gt gt' gm em dj uj a₁ a₂ do' uo)
      (and_congr (alignedMask gt' gt gm em uj dj a₂ a₁ uo do')
        (en D U J J' R R' z z' k l t t' dj uj pr ps dz uz kt lt)))
      (taggedRowExact H hw ha lad tw da bd tag (typed gd ku).2 (typed gu lu).2
        (typed gm do').2 (typed gm uo).2 row row').symm)
  · rintro ⟨j',p',m',n',g',s',ji',ip',jm',bg',bs',gn',op',ec'⟩
    have ej := succUniq H ji' ji
    have ep := unique h.layout.parents ip' ip
    have eg := unique h.first bg' bg
    have es := unique h.second bs' bs
    subst j'; subst p'; subst g'; subst s'
    have eqm := unique hist.1 jm' jm
    have eqn := (uniqueN n' gn').mp op'
    subst m'; subst n'
    apply sameSlots H gc' gc
    intro D f f' k x y df df' kx ky
    obtain ⟨S,t,r,q,v,is',kt,dr,dq,kv,tr⟩ := ec' D f k x df kx
    obtain ⟨S',t',r',q',v',is'',kt',dr',dq',kv',tr'⟩ := ec D f' k y df' ky
    have rd := (h.raw D).mp (zx D (typed gc' df).1)
    have es' := unique rd.family is'' is'
    have er := unique gm dr' dr
    have eq := unique gn dq' dq
    subst S'; subst r'; subst q'
    have et := unique (rd.successor i j S is' ji) kt' kt
    have ev := unique (typed gn dq).2 kv' kv
    subst t'; subst v'
    obtain ⟨_,_,e⟩ := taggedRowExists H hw tw da bd tag (typed gm dr).2
      (typed (typed gn dq).2 kv).2 t
    exact ((e x).mp tr).trans ((e y).mp tr').symm

end IU4102.Native

import IU841Relation
import ICCountable

/-! One bit for each level and pair of finite words. Tests are decoded
by replacement, so the choice graph itself is an element of the model. -/
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

variable {g j L : M}

def pack (j i l k : M) := ∃ p, op i l p ∧ ap j p k

def triple (g j n s t k : M) :=
  ∃ i l m, ap g s i ∧ ap g t l ∧ pack j i l m ∧ pack j n m k

def entry (g j T k : M) := ∃ n a s t, ap T n a ∧ ap a s t ∧ triple g j n s t k

def enc (d : Data M) (g j T c : M) := spec c (fun k => d.N k ∧ entry g j T k)

theorem packDef (j : M) {α : Type} {i l k : (α → M) → M}
    (hi : Form.V i) (hl : Form.V l) (hk : Form.V k) :
    Form.P (fun v => pack j (i v) (l v) (k v)) := by
  apply Form.ex
  exact Form.both (Form.opDef (Form.liftV hi) (Form.liftV hl) (Form.varAt _))
    (Form.apDef (Form.param _) (Form.varAt _) (Form.liftV hk))

theorem tripleDef (g j : M) {α : Type} {n s t k : (α → M) → M}
    (hn : Form.V n) (hs : Form.V s) (ht : Form.V t) (hk : Form.V k) :
    Form.P (fun v => triple g j (n v) (s v) (t v) (k v)) := by
  apply Form.ex
  apply Form.ex
  apply Form.ex
  apply Form.both (Form.apDef (Form.param _) (Form.liftV (Form.liftV (Form.liftV hs))) (Form.varAt _))
  apply Form.both (Form.apDef (Form.param _) (Form.liftV (Form.liftV (Form.liftV ht))) (Form.varAt _))
  exact Form.both (packDef j (Form.varAt _) (Form.varAt _) (Form.varAt _))
    (packDef j (Form.liftV (Form.liftV (Form.liftV hn))) (Form.varAt _)
      (Form.liftV (Form.liftV (Form.liftV hk))))

theorem entryDef (g j : M) : Binary (entry g j) := by
  intro α x y hx hy
  apply Form.ex
  apply Form.ex
  apply Form.ex
  apply Form.ex
  apply Form.both (Form.apDef (Form.liftV (Form.liftV (Form.liftV (Form.liftV hx))))
    (Form.varAt _) (Form.varAt _))
  exact Form.both (Form.apDef (Form.varAt _) (Form.varAt _) (Form.varAt _))
    (tripleDef g j (Form.varAt _) (Form.varAt _) (Form.varAt _)
      (Form.liftV (Form.liftV (Form.liftV (Form.liftV hy)))))

theorem encDef (d : Data M) (g j : M) : Binary (enc d g j) := by
  intro α x y hx hy
  apply Form.all
  exact Form.equiv (Form.mem (Form.varAt _) (Form.liftV hy))
    (Form.both (Form.mem (Form.varAt _) (Form.param _))
      (entryDef g j (Form.liftV hx) (Form.varAt _)))

theorem encExists (h : d.ZF) (g j T : M) : ∃ c, enc d g j T c :=
  h.separation {k | entry g j T k} (entryDef g j (Form.param _) (Form.varAt (0 : Fin 1))) d.w

theorem wordHist (h : d.ZF) {s : M} (hs : d.word s) : IU842.hist d.w s := by
  obtain ⟨n,hn,hf⟩ := hs
  have two : d.N d.b := nextN h (nextN h h.inductiveNat.1 h.one) h.two
  refine ⟨n,hn,?_,(fn842.mpr hf).2⟩
  intro p hp
  obtain ⟨i,x,hi,hx,op⟩ := hf.1 p hp
  exact ⟨i,x,hi,natSub h two _ hx,op⟩

variable (ig : IU842.inj g (IU842.hist d.w) (IU842.N d.w))
  (ij : IU842.inj j (IU842.box d.w d.w) (IU842.N d.w))

include ij in
theorem packInj {a b x y k : M} (u : pack j a b k) (v : pack j x y k) :
    a = x ∧ b = y := by
  obtain ⟨p,o,hp⟩ := u
  obtain ⟨q,r,hq⟩ := v
  obtain rfl := ij.2 p q k hp hq
  exact opUnique o r

include ij ig in
theorem tripleInj {n a b l x y k : M} (u : triple g j n a b k) (v : triple g j l x y k) :
    n = l ∧ a = x ∧ b = y := by
  obtain ⟨s,t,m,as',bt,st,p⟩ := u
  obtain ⟨i,r,w,xi,yr,ir,q⟩ := v
  obtain ⟨rfl,rfl⟩ := packInj ij p q
  obtain ⟨rfl,rfl⟩ := packInj ij st ir
  exact ⟨rfl,ig.2 _ _ _ as' xi,ig.2 _ _ _ bt yr⟩

include ig ij in
theorem tripleExists (h : d.ZF) {n s t : M} (hn : d.N n) (hs : d.word s) (ht : d.word t) :
    ∃ k, d.N k ∧ triple g j n s t k := by
  have link : ∀ i l, d.N i → d.N l → ∃ k, d.N k ∧ pack j i l k := by
    intro i l hi hl
    obtain ⟨p,op⟩ := h.pairSet i l
    obtain ⟨k,⟨hk,pk⟩,_⟩ := (fn842.mp ij.1).2 p ⟨i,l,hi,hl,op⟩
    exact ⟨k,hk,p,op,pk⟩
  obtain ⟨i,⟨hi,si⟩,_⟩ := (fn842.mp ig.1).2 s (wordHist h hs)
  obtain ⟨l,⟨hl,tl⟩,_⟩ := (fn842.mp ig.1).2 t (wordHist h ht)
  obtain ⟨m,hm,p⟩ := link _ _ hi hl
  obtain ⟨k,hk,q⟩ := link _ _ hn hm
  exact ⟨k,hk,i,l,m,si,tl,p,q⟩

include ig ij in
theorem decodeEntry (h : d.ZF) {T c a n s t : M} (ht : d.test L T) (ec : enc d g j T c)
    (na : ap T n a) (hs : d.word s) (hw : d.word t) :
    ap a s t ↔ ∃ k, E k c ∧ triple g j n s t k := by
  constructor
  · intro st
    obtain ⟨k,hk,u⟩ := tripleExists ig ij h (apTyped ht.1.1 na).1 hs hw
    exact ⟨k,(ec k).mpr ⟨hk,n,a,s,t,na,st,u⟩,u⟩
  · rintro ⟨k,hk,u⟩
    obtain ⟨l,b,x,y,lb,xy,v⟩ := ((ec k).mp hk).2
    obtain ⟨rfl,rfl,rfl⟩ := tripleInj ig ij u v
    obtain rfl := apUnique ht.1 na lb
    exact xy

include ig ij in
theorem decodeUnique (h : d.ZF) {T V c : M} (ht : d.test L T) (hv : d.test L V)
    (et : enc d g j T c) (ev : enc d g j V c) : T = V := by
  have agree : ∀ n a b, ap T n a → ap V n b → a = b := by
    intro n a b na nb
    have ra := (apTyped ht.1.1 na).2
    have rb := (apTyped hv.1.1 nb).2
    apply graphExt h ra rb
    intro s t
    constructor
    · intro st
      obtain ⟨hs,hw⟩ := apTyped ra st
      exact (decodeEntry ig ij h hv ev nb hs hw).mpr
        ((decodeEntry ig ij h ht et na hs hw).mp st)
    · intro st
      obtain ⟨hs,hw⟩ := apTyped rb st
      exact (decodeEntry ig ij h ht et na hs hw).mpr
        ((decodeEntry ig ij h hv ev nb hs hw).mp st)
  apply graphExt h ht.1.1 hv.1.1
  intro n a
  constructor
  · intro na
    obtain ⟨b,⟨_,nb⟩,_⟩ := hv.1.2 n (apTyped ht.1.1 na).1
    exact (agree n a b na nb).symm ▸ nb
  · intro na
    obtain ⟨b,⟨_,nb⟩,_⟩ := ht.1.2 n (apTyped hv.1.1 na).1
    exact agree n b a nb na ▸ nb

theorem chooseCodes (h : d.ZF) (ad : d.AD) (L : M) : d.chooseCodes L := by
  intro P hp full
  obtain ⟨g,ig⟩ := (zf842 h).countableHistory
  obtain ⟨j,ij,_⟩ := (zf842 h).opNatPair
  obtain ⟨C,hc⟩ := h.power d.w
  let R (i c : M) := d.N i ∧ ∃ T, d.test L T ∧ (i,T) ∈ P ∧ enc d g j T c
  have dr : Binary R := by
    intro α x y hx hy
    apply Form.both (Form.mem hx (Form.param _))
    apply Form.ex
    exact Form.both (Form.testDef d L (Form.varAt _))
      (Form.both (binaryOf hp (Form.liftV hx) (Form.varAt _))
        (encDef d g j (Form.varAt _) (Form.liftV hy)))
  obtain ⟨S,rs,es⟩ := h.graphSet (A := d.w) (B := C) R dr (by
    rintro i c ⟨hi,T,_,_,ec⟩
    exact ⟨hi,(hc c).mpr (fun k hk => ((ec k).mp hk).1)⟩)
  obtain ⟨F,hF,eF⟩ := (zf842 h).choiceReal (ad842 h ad) hc S (by
    intro i hi
    obtain ⟨T,ht,pt⟩ := full i hi
    obtain ⟨c,ec⟩ := encExists h g j T
    have it := (es i c).mpr ⟨hi,T,ht,pt,ec⟩
    exact ⟨c,(apTyped rs it).2,it⟩)
  let Q (i T : M) := d.test L T ∧ (i,T) ∈ P ∧ ∃ c, ap F i c ∧ enc d g j T c
  have dq : Binary Q := by
    intro α x y hx hy
    apply Form.both (Form.testDef d L hy)
    apply Form.both (binaryOf hp hx hy)
    apply Form.ex
    exact Form.both (Form.apDef (Form.param _) (Form.liftV hx) (Form.varAt _))
      (encDef d g j (Form.liftV hy) (Form.varAt _))
  obtain ⟨f,hf,ef⟩ := collect h d.w (d.test L) Q dq (by
    intro i hi
    obtain ⟨c,⟨_,ic⟩,_⟩ := (fn842.mp hF).2 i hi
    obtain ⟨_,T,ht,pt,ec⟩ := (es i c).mp (eF i c ic)
    refine ⟨T,⟨ht,pt,c,ic,ec⟩,?_⟩
    rintro V ⟨hv,_,b,ib,eb⟩
    obtain rfl := apUnique (fn842.mp hF) ic ib
    exact decodeUnique ig ij h hv ht eb ec) (fun _ _ _ x => x.1)
  exact ⟨f,hf,fun i T it => ((ef i T).mp it).2.2.1⟩
end IU841.Link

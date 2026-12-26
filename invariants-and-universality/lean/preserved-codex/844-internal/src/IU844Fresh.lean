import IU844Alternatives
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c D n m b i j k a x r s t y u v : M}
set_option maxHeartbeats 19200000

theorem DoubleRun.parity (hd : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (hi : i ∈ᵐ w) :
    (∃ n, App D n i) ∨ (∃ n j, App D n j ∧ Succ j i) := by
  let P := fun l => (∃ n, App D n l) ∨ (∃ n j, App D n j ∧ Succ j l)
  have dp : PredD (fun a : Fin 1 → M => P (a 0)) := by
    unfold P
    repeat' first | apply FO.succ | in_step
  refine zf.inductionOn hw P dp (fun z e => .inl ⟨z,hd.2.1 z e⟩) ?_ i hi
  rintro l p _ sp (⟨n,hn⟩|⟨n,d,hn,sl⟩)
  · exact .inr ⟨n,l,hn,sp⟩
  · have nw := hd.1.1.domain hn
    obtain ⟨k,sk,_⟩ := hw.1.2 n nw
    obtain ⟨a,b,sa,sb,app⟩ := hd.2.2 n k d nw sk hn
    obtain rfl := zf.succUnique sl sa
    obtain rfl := zf.succUnique sp sb
    exact .inl ⟨k,app⟩

/-- Coordinate i of the independent block for round n is the index
2^i (2n+1), using the previously constructed internal injection. -/
def Pull (w D n r i a : M) : Prop :=
  ∃ j, PairCode w D n i j ∧ App r j a

def Block (w D n m b r u : M) : Prop :=
  Maps u m b ∧ ∀ i a, App u i a → Pull w D n r i a

theorem FO.pull (w D : M) {α : Type} {x y z v : (α → M) → M}
    (hx : TermD x) (hy : TermD y) (hz : TermD z) (hv : TermD v) :
    PredD (fun a => Pull w D (x a) (y a) (z a) (v a)) := by
  unfold Pull
  repeat' first | apply FO.pairCode | in_step

theorem FO.block (w D : M) {α : Type} {i j b r u : (α → M) → M}
    (hi : TermD i) (hj : TermD j) (hb : TermD b) (hr : TermD r) (hu : TermD u) :
    PredD (fun a => Block w D (i a) (j a) (b a) (r a) (u a)) := by
  unfold Block
  repeat' first | apply FO.pull | apply FO.maps | in_step

theorem Pull.single (p : Pull w D n r i a) (q : Pull w D n r i x)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D) (hn : n ∈ᵐ w) (hi : i ∈ᵐ w)
    (gr : Graph r w) : a = x := by
  obtain ⟨j,cj,aj⟩ := p
  obtain ⟨k,ck,ak⟩ := q
  obtain rfl := (hd.pairTotal zf hw hn hi).unique cj ck
  exact gr.unique aj ak

theorem Block.single (p : Block w D n m b r u) (q : Block w D n m b r v)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D) (hn : n ∈ᵐ w) (hm : m ∈ᵐ w)
    (gr : Graph r w) : u = v := by
  refine zf.graph_ext p.1.1 q.1.1 ?_
  intro i hi a
  obtain ⟨x,hx⟩ := p.1.1.total hi
  obtain ⟨y,hy⟩ := q.1.1.total hi
  obtain rfl := (p.2 i x hx).single (q.2 i y hy) zf hw hd hn (zf.natSub hw hm i hi) gr
  exact ⟨fun h => p.1.1.unique hx h ▸ hy,fun h => q.1.1.unique hy h ▸ hx⟩

theorem DoubleRun.block (hd : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (hn : n ∈ᵐ w) (hm : m ∈ᵐ w) (mr : Maps r w b) : ∃ u, Block w D n m b r u := by
  have dr : Internal₂ (Pull w D n r) :=
    fun hi ha => FO.pull w D (FO.const n) (FO.const r) hi ha
  have tot : ∀ i, i ∈ᵐ m → ∃! a, Pull w D n r i a := by
    intro i hi
    have iw := zf.natSub hw hm i hi
    obtain ⟨j,cj,_⟩ := hd.pairTotal zf hw hn iw
    obtain ⟨a,aj⟩ := mr.1.total cj.value
    exact ⟨a,⟨j,cj,aj⟩,fun _ h => h.single ⟨j,cj,aj⟩ zf hw hd hn iw mr.1⟩
  obtain ⟨u,gu,ru⟩ := zf.graphOf _ m dr tot
  refine ⟨u,⟨gu,?_⟩,fun i a h => ((ru i a).1 h).2⟩
  intro i a _ app
  obtain ⟨_,j,cj,aj⟩ := (ru i a).1 app
  exact mr.2 j a cj.value aj

theorem Block.open_read (p : Block w D n m b r u)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D) (hn : n ∈ᵐ w) (hm : m ∈ᵐ w) :
    ∃ j, j ∈ᵐ w ∧ ∀ t, PrefixEq r t j → Block w D n m b t u := by
  have dr : Internal₂ (PairCode w D n) := fun hi hk => FO.pairCode w D (FO.const _) hi hk
  have tt : ∀ i, i ∈ᵐ m → ∃ k, k ∈ᵐ w ∧ PairCode w D n i k := by
    intro i hi
    obtain ⟨k,hk,_⟩ := hd.pairTotal zf hw hn (zf.natSub hw hm i hi)
    exact ⟨k,hk.value,hk⟩
  obtain ⟨j,hj,mx⟩ := zf.finiteBound hw hm _ dr tt
  refine ⟨j,hj,fun t eq => ⟨p.1,?_⟩⟩
  intro i a app
  have im := p.1.1.domain app
  obtain ⟨k,kj,ck⟩ := mx i im
  obtain ⟨l,cl,al⟩ := p.2 i a app
  obtain rfl := (hd.pairTotal zf hw hn (zf.natSub hw hm i im)).unique ck cl
  exact ⟨k,ck,(eq k kj a).1 al⟩

/-- Changing just the chosen round's coordinates cannot affect any other round. -/
def SameOff (w D n m r t : M) : Prop :=
  ∀ j, j ∈ᵐ w → (¬ ∃ i, i ∈ᵐ m ∧ PairCode w D n i j) → ∀ a, App r j a ↔ App t j a

theorem Block.unchanged {l k : M} (p : Block w D l k b r u)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D) (hm : m ∈ᵐ w) (hk : k ∈ᵐ w)
    (diff : ¬ l = n) (change : SameOff w D n m r t) :
    Block w D l k b t u := by
  refine ⟨p.1,?_⟩
  intro i a app
  obtain ⟨j,cj,aj⟩ := p.2 i a app
  have iw := zf.natSub hw hk i (p.1.1.domain app)
  refine ⟨j,cj,(change j cj.value ?_ a).1 aj⟩
  rintro ⟨x,hx,h⟩
  exact diff (cj.injective h zf hw hd iw (zf.natSub hw hm x hx)).1

end IU844

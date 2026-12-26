import IU844Horizon
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b coin D T P n i j I L t J N X Y A B V W k m : M}
variable {G : M → M → M → Prop}
set_option maxHeartbeats 25000000
set_option maxRecDepth 6900

theorem Injection.product {A' B' : M} (h : Injection A A') (k : Injection B B')
    (zf : ZF M) (p : Product A B X) (q : Product A' B' Y) : Injection X Y := by
  obtain ⟨f,mf,if'⟩ := h
  obtain ⟨g,mg,ig⟩ := k
  let R := fun a b u => ∃ v z, App f a v ∧ App g b z ∧ Ordered v z u
  have dR : Internal₃ R := by
    intro α a b t ha hb ht
    unfold R
    inside
  have tt : ∀ a b, a ∈ᵐ A → b ∈ᵐ B → ∃! u, R a b u := by
    intro a b ha hb
    obtain ⟨x,ax⟩ := mf.1.total ha
    obtain ⟨y,by'⟩ := mg.1.total hb
    obtain ⟨u,hu⟩ := zf.ordered x y
    refine ⟨u,⟨x,y,ax,by',hu⟩,?_⟩
    rintro z ⟨l,r,al,br,ord⟩
    obtain rfl := mf.1.unique ax al
    obtain rfl := mg.1.unique by' br
    exact zf.ordered_unique ord hu
  obtain ⟨v,mv,rep⟩ := zf.pairMap dR p tt
  refine ⟨v,⟨mv,?_⟩,?_⟩
  · intro a u _ app
    obtain ⟨x,y,hx,hy,_,r,s,xr,ys,e⟩ := (rep a u).1 app
    exact (q u).2 ⟨r,s,mf.2 x r hx xr,mg.2 y s hy ys,e⟩
  · intro a b u av bv
    obtain ⟨x,y,_,_,e,r,s,xr,ys,ord⟩ := (rep a u).1 av
    obtain ⟨x',y',_,_,e',r',s',xr',ys',ord'⟩ := (rep b u).1 bv
    obtain ⟨rfl,rfl⟩ := ord.inj ord'
    obtain rfl := if' x x' r xr xr'
    obtain rfl := ig y y' s ys ys'
    exact zf.ordered_unique e e'

theorem NExpTwo.embeds {u v : M} (p : NExpTwo n u) (q : NExpTwo m v)
    (zf : ZF M) (le : Sub n m) : Injection u v := by
  obtain ⟨P,hp,ep⟩ := p
  obtain ⟨Q,hq,eq⟩ := q
  have pq : Sub P Q := fun x hx => (hq x).2 (((hp x).1 hx).trans le)
  exact (ep.embeds.trans (pq.embeds zf) zf).trans (eq.inverse zf).embeds zf

def Encode (f x y u : M) : Prop := ∃ p, Ordered x y p ∧ App f p u

def Encoder (L t Y f : M) : Prop :=
  InjectiveGraph f ∧ (∀ p a b, App f p a → App f p b → a = b) ∧ ∀ x u V, x ∈ᵐ Y → App L u V → ¬ t ∈ᵐ V →
    ∃ v B, Encode f x u v ∧ App L v B

theorem Legal.encoder (leg : Legal w c n L) (zf : ZF M) (hw : Omega w)
    (hf : Fair w c coin) (tb : Two b) (hn : n ∈ᵐ w) (sj : Succ n j)
    (fs : FuncSpace j b Y) (tc : t ∈ᵐ c) : ∃ f, Encoder L t Y f := by
  obtain ⟨l,e,d,m,bits,W,N,sl,se,_,pow,_,_,_,nw,eq,gl,_,pay⟩ := leg
  obtain rfl := zf.succUnique sj sl
  obtain ⟨u,_,pu,eu⟩ := hf.wordEquip zf hw (zf.smem hw hn sj) tb fs
  have yd := (eu.inverse zf).embeds.trans (pu.embeds pow zf se.sub) zf
  obtain ⟨J,M',r,hJ,_,ej,⟨Z,hZ,er⟩,rn⟩ := pay t tc
  obtain ⟨X,hX⟩ := zf.product Y J
  have xz := yd.product ej.embeds zf hX hZ
  have rN := (zf.transitiveNat hw nw r rn).embeds zf
  obtain ⟨f,mf,inj⟩ := ((xz.trans (er.inverse zf).embeds zf).trans rN zf).trans
    (eq.inverse zf).embeds zf
  refine ⟨f,inj,fun _ _ _ a b => mf.1.unique a b,?_⟩
  intro x u V xy uv miss
  have uj := (hJ u).2 ⟨gl.domain uv,V,uv,miss⟩
  obtain ⟨p,hp⟩ := zf.ordered x u
  have px := (hX p).2 ⟨x,u,xy,uj,hp⟩
  obtain ⟨v,pv⟩ := mf.1.total px
  obtain ⟨B,hB⟩ := gl.total (mf.2 p v px pv)
  exact ⟨v,B,⟨p,hp,pv⟩,hB⟩

theorem Encode.inj {f x u v y z : M} (p : Encode f x u v) (q : Encode f y z v)
    (inj : InjectiveGraph f) : x = y ∧ u = z := by
  obtain ⟨l,e,lv⟩ := p
  obtain ⟨r,e',rv⟩ := q
  obtain rfl := inj l r v lv rv
  exact e.inj e'

theorem FO.encode {α : Type} {f x u v : (α → M) → M}
    (hf : TermD f) (hx : TermD x) (hu : TermD u) (hv : TermD v) :
    PredD (fun a => Encode (f a) (x a) (u a) (v a)) := by
  unfold Encode
  inside

theorem FO.encoder (t Y : M) : Internal₂ (fun L f => Encoder L t Y f) := by
  intro α x y hx hy
  unfold Encoder InjectiveGraph
  repeat' first | apply FO.encode | in_step

def Encoders (N n t Y : M) (G : M → M → M → Prop) (E : M) : Prop :=
  Graph E N ∧ ∀ k f L, App E k f → G n k L → Encoder L t Y f

theorem Experiment.encoders (e : Experiment w c b D T I P n i G)
    (hf : Fair w c coin) (sj : Succ n j) (fs : FuncSpace j b Y)
    (tc : t ∈ᵐ c) (nw : N ∈ᵐ w) : ∃ E, Encoders N n t Y G E := by
  let R := fun k f => ∀ L, G n k L → Encoder L t Y f
  have dr : Internal₂ R := by
    intro α x y hx hy
    have dg : Internal₃ G := e.src.1
    unfold R
    repeat' first | apply dg | apply FO.encoder | in_step
  have tt : ∀ k, k ∈ᵐ N → ∃ f, R k f := by
    intro k hk
    obtain ⟨⟨L,g,un⟩,sp⟩ := e.src.2 n k e.nw (e.zf.natSub e.hw nw k hk)
    obtain ⟨f,ef⟩ := (sp L g).1.encoder e.zf e.hw hf e.bits e.nw sj fs tc
    exact ⟨f,fun A ga => (un A ga).symm ▸ ef⟩
  obtain ⟨E,ge,re⟩ := e.zf.finiteChoice e.hw nw dr tt
  exact ⟨E,ge,fun k f L app => re k f app L⟩

end IU844

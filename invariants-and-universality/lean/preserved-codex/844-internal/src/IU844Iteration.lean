import IU844Bank
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w n m z x y a b D : M} {R : M → M → M → Prop}
set_option maxHeartbeats 13500000

def Iter (w z : M) (R : M → M → M → Prop) (n y : M) : Prop :=
  ∃ j p, Succ n j ∧ Maps p j w ∧ App p n y ∧
    (∀ e, EmptySet e → App p e z) ∧
    ∀ i l u v, l ∈ᵐ j → Succ i l → App p i u → App p l v → R i u v

theorem Iter.value (h : Iter w z R n y) : y ∈ᵐ w := by
  obtain ⟨j,p,s,mp,app,_⟩ := h
  exact mp.2 n y s.mem app

theorem Iter.zero (e : EmptySet n) (h : Iter w z R n y) : y = z := by
  obtain ⟨j,p,_,mp,app,hz,_⟩ := h
  exact mp.1.unique app (hz n e)

theorem Iter.base (zf : ZF M) (e : EmptySet n) (hz : z ∈ᵐ w) : Iter w z R n z := by
  obtain ⟨j,s⟩ := zf.adjoin n n
  have mn : Maps n n w := ⟨⟨fun i h => absurd h (e i),fun i h => absurd h (e i)⟩,
    fun i _ h => absurd h (e i)⟩
  obtain ⟨p,mp,_,app⟩ := zf.append mn s hz
  refine ⟨j,p,s,mp,app,fun u hu => (zf.emptyUnique e hu) ▸ app,?_⟩
  intro i l _ _ hl sl
  rcases (s l).1 hl with ln|rfl
  · exact absurd ln (e l)
  · exact absurd sl.mem (e i)

theorem Iter.next (zf : ZF M) (hw : Omega w) (hn : n ∈ᵐ w)
    (s : Succ n m) (h : Iter w z R n x) (hy : y ∈ᵐ w) (r : R n x y) :
    Iter w z R m y := by
  obtain ⟨j,p,sj,mp,app,hz,step⟩ := h
  obtain rfl := zf.succUnique s sj
  obtain ⟨l,sl,_⟩ := hw.1.2 m (zf.smem hw hn s)
  obtain ⟨q,mq,eq,qy⟩ := zf.append mp sl hy
  refine ⟨l,q,sl,mq,qy,fun e he => (eq e (mp.1.domain (hz e he)) z).2 (hz e he),?_⟩
  intro i k a b hk sk qa qb
  rcases (sl k).1 hk with km|e
  · have im := zf.transitiveNat hw (zf.smem hw hn s) k km i sk.mem
    exact step i k a b km sk ((eq i im a).1 qa) ((eq k km b).1 qb)
  · subst k
    obtain rfl := zf.succInject s sk
    obtain rfl := mq.1.unique qy qb
    obtain rfl := mp.1.unique app ((eq n s.mem a).1 qa)
    exact r

theorem Iter.prev (zf : ZF M) (hw : Omega w) (hn : n ∈ᵐ w) (s : Succ n m)
    (h : Iter w z R m y) : ∃ x, Iter w z R n x ∧ R n x y := by
  obtain ⟨j,p,sj,mp,app,hz,step⟩ := h
  obtain ⟨q,mq,eq⟩ := zf.initial mp sj.sub
  obtain ⟨u,qu⟩ := mq.1.total s.mem
  have pu := (eq n s.mem u).1 qu
  have mw := zf.smem hw hn s
  refine ⟨u,⟨m,q,s,mq,qu,?_,?_⟩,step n m u y sj.mem s pu app⟩
  · intro e he
    have em := (s e).2 (zf.zeroBelow hw he hn)
    exact (eq e em z).2 (hz e he)
  · intro i l a b lm sl qa qb
    have im := zf.transitiveNat hw mw l lm i sl.mem
    exact step i l a b (sj.sub l lm) sl ((eq i im a).1 qa) ((eq l lm b).1 qb)

theorem FO.iter (w z : M) (dr : Internal₃ R) : Internal₂ (Iter w z R) := by
  intro α n y hn hy
  unfold Iter EmptySet
  repeat' first | apply dr | apply FO.succ | apply FO.maps | in_step

theorem iterTotal (zf : ZF M) (hw : Omega w) (hz : z ∈ᵐ w)
    (dR : Internal₃ R)
    (tR : ∀ n x, n ∈ᵐ w → x ∈ᵐ w → ∃! y, y ∈ᵐ w ∧ R n x y)
    (hn : n ∈ᵐ w) : ∃! y, Iter w z R n y := by
  have d : PredD (fun v : Fin 1 → M => ∃! y, Iter w z R (v 0) y) := by
    have di : Internal₂ (Iter w z R) := FO.iter w z dR
    unfold ExistsUnique
    repeat' first | apply di | in_step
  refine zf.inductionOn hw (fun i => ∃! y, Iter w z R i y) d
    (fun _ e => ⟨z,Iter.base zf e hz,fun _ h => Iter.zero e h⟩) ?_ n hn
  rintro i j hi s ⟨x,hx,un⟩
  obtain ⟨y,⟨hy,r⟩,uniq⟩ := tR i x hi hx.value
  refine ⟨y,Iter.next zf hw hi s hx hy r,?_⟩
  intro u hu
  obtain ⟨v,hv,r'⟩ := Iter.prev zf hw hi s hu
  obtain rfl := un v hv
  exact uniq u ⟨hu.value,r'⟩

def PairCode (w D a b y : M) : Prop :=
  ∃ d o, App D a d ∧ Succ d o ∧ Iter w o (fun _ x k => App D x k) b y

theorem FO.pairCode (w D : M) : Internal₃ (PairCode w D) := by
  intro α a b y ha hb hy
  unfold PairCode Iter EmptySet
  repeat' first | apply FO.succ | apply FO.maps | in_step

theorem DoubleRun.pairTotal (hd : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (ha : a ∈ᵐ w) (hb : b ∈ᵐ w) : ∃! y, PairCode w D a b y := by
  obtain ⟨d,app⟩ := hd.1.1.total ha
  obtain ⟨o,s,ho⟩ := hw.1.2 d (hd.1.2 a d ha app)
  let R := fun _ : M => App D
  have dR : Internal₃ R := by
    intro α i x y hi hx hy
    exact FO.app (FO.const D) hx hy
  have tR : ∀ n x, n ∈ᵐ w → x ∈ᵐ w → ∃! y, y ∈ᵐ w ∧ R n x y := by
    intro _ x _ hx
    obtain ⟨k,hk,un⟩ := hd.1.1.2 x hx
    exact ⟨k,⟨hd.1.2 x k hx hk,hk⟩,fun y h => un y h.2⟩
  obtain ⟨y,hy,un⟩ := iterTotal zf hw ho dR tR hb
  refine ⟨y,⟨d,o,app,s,hy⟩,?_⟩
  rintro k ⟨d',o',app',s',hk⟩
  obtain rfl := hd.1.1.unique app app'
  obtain rfl := zf.succUnique s s'
  exact un k hk

end IU844

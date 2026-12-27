import IU13BDyLocal

/-! Affine interpolation in the actual ordered field, including reversed and constant endpoints. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}
variable {K W A C H P Q V U E Y Z : M.obj}

def Between (L : Line M) (p q y : M.obj) :=
  (L.le p y ∧ L.le y q) ∨ (L.le q y ∧ L.le y p)

def Chord (L : Line M) (a b p q f : M.obj) :=
  M.Map f L.X L.X ∧ Regular L L.X f ∧ M.app f a = p ∧ M.app f b = q ∧
    ∀ x, L.lt a x → L.lt x b → Between L p q (M.app f x)

theorem positive_chord (l : L.Valid) (h : L.lt a b) (t' : L.lt p q) :
    ∃ f, M.Map f L.X L.X ∧ Regular L L.X f ∧ M.app f a = p ∧ M.app f b = q ∧
      Increasing M L f := by
  obtain ⟨ha,hb⟩ := less l h
  obtain ⟨hp,hq⟩ := less l t'
  obtain ⟨d,dp,e⟩ := gap l h
  obtain ⟨k,kp,w⟩ := gap l t'
  obtain ⟨v,vp,n⟩ := pos_inv l dp
  have hd := (less l dp).2
  have hk := (less l kp).2
  have hv := (less l vp).2
  let z := L.mul k v
  have hz : M.mem z L.X := mul_in l hk hv
  have m : L.lt L.z z := l.positive _ _ hk hv kp vp
  have u' : L.mul z d = k := by
    unfold z
    rw [l.mul_assoc _ _ _ hk hv hd,l.mul_comm _ _ hv hd,n,l.mul_one _ hk]
  have ya := mul_in l hz ha
  obtain ⟨y,hy,o⟩ := l.neg _ ya
  let c := L.add y p
  have hc : M.mem c L.X := add_in l hy hp
  obtain ⟨f,mf,j'⟩ := affine_map l hc hz
  have inc : Increasing M L f := fun x y mx my ne => by
    rw [j' _ mx,j' _ my]
    exact add_shift l (scale l ne m) hc
  have onto := affine_onto l hc m j'
  have ap : L.add (L.mul z a) c = p := by
    unfold c
    rw [←l.add_assoc _ _ _ ya hy hp,o,zero_add l hp]
  refine ⟨f,mf,?_,(j' _ ha).trans ap,?_,inc⟩
  · intro x hx y z' y' z''
    obtain ⟨r',mr,rfl⟩ := onto _ (less l y').1
    obtain ⟨s,ms,rfl⟩ := onto _ (less l z'').2
    have back (i j) (mi : M.mem i L.X) (mj : M.mem j L.X)
        (u'' : L.lt (M.app f i) (M.app f j)) : L.lt i j := by
      rcases l.total _ _ mi mj with rfl|q'|q'
      · exact (not_back l u'' (.inl rfl)).elim
      · exact q'
      · exact (not_back l u'' (.inr (inc _ _ mj mi q'))).elim
    exact ⟨_,_,back _ _ mr hx y',back _ _ hx ms z'',fun _ my u'' v' =>
      ⟨inc _ _ mr my u'',inc _ _ my ms v'⟩⟩
  · rw [j' _ hb,←e,l.distrib _ _ _ hz ha hd,u',l.add_assoc _ _ _ ya hk hc,
      l.add_comm _ _ hk hc,←l.add_assoc _ _ _ ya hc hk,ap,w]

theorem reversal (l : L.Valid) :
    ∃ g, M.Map g L.X L.X ∧ Regular L L.X g ∧
      (∀ a, M.mem a L.X → M.app g (M.app g a) = a) ∧
      ∀ x y, L.lt x y → L.lt (M.app g y) (M.app g x) := by
  obtain ⟨P,p',m,_⟩ := l.tables
  obtain ⟨R,r'⟩ := M.relate L.X L.X (push L.plus (M.env L.z))
    (fun t => TableAt M (t 2) (t 0) (t 1) (t 3)) (by apply def_table_at)
  change M.Rel L.X L.X R (fun x y => TableAt M L.plus x y L.z) at r'
  obtain ⟨g,k,v'⟩ := select r' fun x mx => by
    obtain ⟨y,my,e⟩ := l.neg _ mx
    have w : TableAt M L.plus x y (L.add x y) :=
      ⟨_,rfl,(m.2 _ ((p' _).mpr ⟨_,_,mx,my,rfl⟩)).2⟩
    exact ⟨y,my,e ▸ w⟩
  have eq (x) (mx : M.mem x L.X) : L.add x (M.app g x) = L.z := table_val m (v' _ mx)
  have flip (x) (mx : M.mem x L.X) : M.app g (M.app g x) = x := by
    have t' := (k.2 _ mx).1
    exact add_cancel l (k.2 _ t').1 mx t'
      ((eq _ t').trans ((l.add_comm _ _ t' mx).trans (eq _ mx)).symm)
  have rev (x y) (e : L.lt x y) : L.lt (M.app g y) (M.app g x) := by
    obtain ⟨hx,hy⟩ := less l e
    apply unshift l (k.2 _ hy).1 (k.2 _ hx).1 hx
    rw [l.add_comm _ _ (k.2 _ hy).1 hx,l.add_comm _ _ (k.2 _ hx).1 hx,eq _ hx,←eq _ hy]
    exact add_shift l e (k.2 _ hy).1
  refine ⟨g,k,?_,flip,rev⟩
  intro x hx a b u' w'
  have t' := rev _ _ u'
  have z := rev _ _ w'
  rw [flip _ hx] at t' z
  refine ⟨_,_,z,t',?_⟩
  intro y _ m' n'
  have y' := rev _ _ n'
  have y'' := rev _ _ m'
  rw [flip _ (less l u').1] at y'
  rw [flip _ (less l w').2] at y''
  exact ⟨y',y''⟩

theorem chord (l : L.Valid) (h : L.lt a b) (mp : M.mem p L.X) (mq : M.mem q L.X) :
    ∃ f, Chord L a b p q f := by
  obtain ⟨ma,mb⟩ := less l h
  rcases l.total _ _ mp mq with rfl|e|e
  · obtain ⟨R,r'⟩ := M.relate L.X L.X (M.env p) (fun t => t 1 = t 2) (by int16410)
    obtain ⟨f,m,k⟩ := select r' (fun _ _ => ⟨p,mp,rfl⟩)
    change ∀ x, M.mem x L.X → M.app f x = p at k
    refine ⟨f,m,?_,k _ ma,k _ mb,?_⟩
    · intro x mx i j hi hj
      rw [k _ mx] at hi hj
      obtain ⟨⟨_,_,ax⟩,⟨_,_,xb⟩⟩ := neighbors l mx
      exact ⟨_,_,ax,xb,fun y my _ _ => by rw [k _ my]; exact ⟨hi,hj⟩⟩
    · intro x ax _
      rw [k _ (less l ax).2]
      exact .inl ⟨.inl rfl,.inl rfl⟩
  · obtain ⟨f,m,h',rfl,rfl,k⟩ := positive_chord l h e
    exact ⟨f,m,h',rfl,rfl,fun x ax xb =>
      .inl ⟨.inr (k _ _ ma (less l ax).2 ax),.inr (k _ _ (less l ax).2 mb xb)⟩⟩
  obtain ⟨g,n,k,v',rev⟩ := reversal l
  obtain ⟨f,m,h',ap,bq,inc⟩ := positive_chord l h (rev _ _ e)
  obtain ⟨R,r'⟩ := M.relate L.X L.X (push f (M.env g))
    (fun t => ∃ z, M.atPair (t 2) (t 0) z ∧ M.atPair (t 3) z (t 1)) (by int16410)
  change M.Rel L.X L.X R (fun x y => ∃ z, M.atPair f x z ∧ M.atPair g z y) at r'
  obtain ⟨F,w,z⟩ := select r' fun x hx =>
    ⟨_,(n.2 _ (m.2 _ hx).1).1,_,(m.2 _ hx).2,(n.2 _ (m.2 _ hx).1).2⟩
  have read (x) (mx : M.mem x L.X) : M.app F x = M.app g (M.app f x) := by
    obtain ⟨y,t',r''⟩ := z _ mx
    rw [map_at m t']
    exact (map_at n r'').symm
  refine ⟨F,w,?_,by rw [read _ ma,ap,v' _ mp],by rw [read _ mb,bq,v' _ mq],?_⟩
  · intro x hx i j p' q'
    rw [read _ hx] at p' q'
    obtain ⟨i',j',u',v'',o⟩ := k _ (m.2 _ hx).1 _ _ p' q'
    obtain ⟨d,d',s,t',f'⟩ := h' _ hx _ _ u' v''
    exact ⟨d,d',s,t',fun y hy l' r'' => by
      rw [read _ hy]
      exact o _ (m.2 _ hy).1 (f' y hy l' r'').1 (f' y hy l' r'').2⟩
  · intro x ax xb
    have mx := (less l ax).2
    have r₁ := rev _ _ (inc _ _ ma mx ax)
    have r₂ := rev _ _ (inc _ _ mx mb xb)
    rw [ap,v' _ mp] at r₁
    rw [bq,v' _ mq] at r₂
    rw [read _ mx]
    exact .inr ⟨.inr r₂,.inr r₁⟩

end IU13B.ModelBT.Line.Dyad

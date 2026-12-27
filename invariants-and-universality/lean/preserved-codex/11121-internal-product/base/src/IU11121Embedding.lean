import IU11121Checks
/-! The interpretation of a checked name is independent of the
certificate, and equality reflects actual ground equality. -/
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {R : Forcing.Order V.toSets}
open IU16410.CohenRealization.BinaryNames (childBound childBound_has)
variable (A : Presentation R) {G : Set V.obj} (g : Generic R G)

variable {x y a b p : V.obj}

theorem agree (hp : R.valid p) (ha : Checked V A.carrier x a)
    (hb : Checked V A.carrier x b) : Bisim V A.edges p a b := by
  let L := fun (s : ℕ → V.obj) (_ u v : V.obj) =>
    ∃ z, Checked V (s 0) z u ∧ Checked V (s 0) z v
  let e := V.env A.carrier
  have lift {z u v q : V.obj} (hu : Checked V A.carrier z u)
      (hv : Checked V A.carrier z v) : Forward R (L e) q u v := by
    rintro r w l ⟨t,_,m⟩
    obtain ⟨i,iz,iw⟩ := from_label hu m
    obtain ⟨j,ij,entry⟩ := to_label hv iz
    exact ⟨r,j,self l.1,⟨r,self l.1,entry r ((A.valid _).mpr l.1)⟩,i,iw,ij⟩
  refine coinduct A L ?_ e ?_ hp ⟨x,ha,hb⟩
  · intro ι _ j k
    unfold L
    apply D.some
    exact (dChecked V (ι 0+1) 0 (j+1)).both (dChecked V (ι 0+1) 0 (k+1))
  · rintro _ _ _ _ ⟨_,u,v⟩
    exact ⟨lift u v,lift v u⟩

def Clash (V : ZFCModel.{0}) (C E x : V.obj) :=
  ∃ y a b p, x ≠ y ∧ V.mem p C ∧ Checked V C x a ∧ Checked V C y b ∧ Bisim V E p a b

theorem dClash (V : ZFCModel.{0}) (C E x : ℕ) :
    V.D (fun s => Clash V (s C) (s E) (s x)) := by
  unfold Clash
  apply D.some
  apply D.some
  apply D.some
  apply D.some
  exact (D.equal V (x+4) 3).neg.both ((D.atom V 0 (C+4)).both
    ((dChecked V (C+4) (x+4) 2).both ((dChecked V (C+4) 3 1).both
      (dBisim V (E+4) 0 2 1))))

theorem reflect (hp : R.valid p) (ha : Checked V A.carrier x a)
    (hb : Checked V A.carrier y b) (h : Bisim V A.edges p a b) : x = y := by
  obtain ⟨H,t,m⟩ := ground_transitive_cover V x
  obtain ⟨T,cut⟩ := V.cut H (push A.carrier (V.env A.edges)) _ (dClash V 1 2 0)
  have read (z : V.obj) : V.mem z T ↔ V.mem z H ∧ Clash V A.carrier A.edges z := cut z
  by_contra ne
  have bad := (read _).mpr ⟨m,y,a,b,p,ne,(A.valid _).mpr hp,ha,hb,h⟩
  obtain ⟨z,bz,low⟩ := V.laws.foundation T (fun e => V.laws.empty_spec _ (e ▸ bad))
  obtain ⟨zh,w,u,v,q,neq,qc,zu,wv,rel⟩ := (read z).mp bz
  have qv := (A.valid q).mp qc
  have ok {i j c d r : V.obj} (iz : V.mem i z) (ic : Checked V A.carrier i c)
      (jd : Checked V A.carrier j d) (rv : R.valid r) (match' : Bisim V A.edges r c d) :
      i = j := Classical.byContradiction fun diff => low i iz ((read _).mpr
        ⟨t z zh _ iz,j,c,d,r,diff,(A.valid r).mpr rv,ic,jd,match'⟩)
  have step := bisim_step A qv rel
  apply neq
  apply V.laws.ext
  intro i
  constructor
  · intro iz
    obtain ⟨c,ic,ec⟩ := to_label zu iz
    obtain ⟨r,d,l,⟨s,_,m'⟩,k⟩ := step.1 q c (self qv) ⟨q,self qv,ec _ qc⟩
    obtain ⟨j,jw,jd⟩ := from_label wv m'
    exact (ok iz ic jd l.1 k).symm ▸ jw
  · intro iw
    obtain ⟨d,id',ed⟩ := to_label wv iw
    obtain ⟨r,c,l,⟨s,_,m'⟩,k⟩ := step.2 q d (self qv) ⟨q,self qv,ed _ qc⟩
    obtain ⟨j,jz,jc⟩ := from_label zu m'
    exact (ok jz jc id' l.1 (symmetric A l.1 k)) ▸ jz

noncomputable def check (x : V.obj) : g.Domain :=
  g.name (labels_total V A.carrier x).choose

theorem check_eq (ha : Checked V A.carrier x a) : check A g x = g.name a := by
  obtain ⟨p,hp⟩ := g.nonempty
  have vp := g.valid _ hp
  exact g.name_eq.mpr ⟨p,hp,(match_iff A vp).mp
    (agree A vp (labels_total V A.carrier x).choose_spec ha)⟩

theorem check_injective : Function.Injective (check A g) := by
  intro x y h
  obtain ⟨p,hp,e⟩ := g.name_eq.mp h
  have vp := g.valid _ hp
  exact reflect A vp (labels_total V A.carrier x).choose_spec
    (labels_total V A.carrier y).choose_spec ((match_iff A vp).mpr e)

theorem old_members (x : V.obj) (z : g.Domain) :
    g.mem z (check A g x) ↔ ∃ y, V.mem y x ∧ check A g y = z := by
  obtain ⟨u,hu⟩ := labels_total V A.carrier x
  rw [check_eq A g hu,g.members]
  constructor
  · rintro ⟨v,p,_,m,rfl⟩
    obtain ⟨y,yx,yv⟩ := from_label hu m
    exact ⟨y,yx,check_eq A g yv⟩
  · rintro ⟨y,yx,rfl⟩
    obtain ⟨v,hv,m⟩ := to_label hu yx
    obtain ⟨p,hp⟩ := g.nonempty
    exact ⟨v,p,hp,m _ ((A.valid p).mpr (g.valid _ hp)),(check_eq A g hv).symm⟩

theorem old_iff (x y : V.obj) : g.mem (check A g x) (check A g y) ↔ V.mem x y := by
  rw [old_members]
  exact ⟨fun ⟨_,m,e⟩ => check_injective A g e ▸ m,fun m => ⟨_,m,rfl⟩⟩

theorem generic_object :
    ∃ F : g.Domain, ∀ z, g.mem z F ↔ ∃ p ∈ G, check A g p = z := by
  obtain ⟨T,h,tot⟩ := family (x := A.carrier) (fun y _ => labels_total V A.carrier y)
  obtain ⟨U,u⟩ := V.relate (V.sUnion (V.sUnion T)) A.carrier (V.env T)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (D.atPair V 5 1 0)
  refine ⟨g.name U,fun z => (g.members _ _).trans ?_⟩
  constructor
  · rintro ⟨v,p,hp,m,rfl⟩
    obtain ⟨x,y,hx,hy,e⟩ := u.1 _ m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ⟨p,hp,check_eq A g ⟨T,h,(u.2 _ _ hx hy).mp m⟩⟩
  · rintro ⟨p,hp,rfl⟩
    have c := (A.valid _).mpr (g.valid p hp)
    obtain ⟨v,m⟩ := tot p c
    exact ⟨v,p,hp,(u.2 _ _ (second_bound m) c).mpr m,(check_eq A g ⟨T,h,m⟩).symm⟩

end IU11121.Extension

import IU841OpenMap
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {P f g m r L : M}
open IU842 (allY)

variable {p : M}

def atStep (d : Data M) (f n i x : M) :=
  E x d.C ∧ ∃ y t, ap f x y ∧ ap y n t ∧ E i t

theorem stepRead (h : d.Inputs K) (hl : d.fair L) {F : NatI h.zf → NatI h.zf}
    (coord : Coordinate h.zf p F) (lift : Data.lifted p f g) (n i v : M) :
    read L (atStep d f n i) v ↔ read L (atStep d g n i) v := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  obtain ⟨a,ea⟩ := z.sep d.C (fun x => ∃ y t, IU842.G f x y ∧ IU842.G y n t ∧ IU842.e i t)
    (by fm)
  have ax : sub a d.C := fun _ t => ((ea _).mp t).1
  obtain ⟨u,iu⟩ := z.inverseExists (fn842.mpr coord.fn') a
  have eu : spec u (atStep d g n i) := by
    intro x
    constructor
    · intro xu
      obtain ⟨s,xs,sa⟩ := (iu _).mp xu
      obtain ⟨_,y,t,sy,yt,it⟩ := (ea _).mp sa
      exact ⟨(apTyped coord.fn'.1 xs).1,y,t,(lift _ _ xs y).mpr sy,yt,it⟩
    · rintro ⟨xc,y,t,xy,yt,it⟩
      obtain ⟨s,⟨sc,xs⟩,_⟩ := coord.fn'.2 _ xc
      exact (iu _).mpr ⟨s,xs,(ea _).mpr ⟨sc,y,t,(lift _ _ xs y).mp xy,yt,it⟩⟩
  constructor
  · rintro ⟨b,eb,bv⟩
    have e := h.zf.unique eb ea
    subst b
    exact ⟨u,eu,projectMass h hl coord ax iu _ bv⟩
  · rintro ⟨b,eb,bv⟩
    have e := h.zf.unique eb eu
    subst b
    obtain ⟨w,⟨_,aw⟩,_⟩ := hl.1.1.1.2 a ax
    have eq := apUnique hl.1.1.1 (projectMass h hl coord ax iu _ aw) bv
    exact ⟨a,ea,eq ▸ aw⟩

theorem sameLower (h : d.Inputs K) (hl : d.fair L) {F : NatI h.zf → NatI h.zf}
    (coord : Coordinate h.zf p F) (lift : Data.lifted p f g) (n r : M) :
    d.lower d.C L f n r ↔ d.lower d.C L g n r := by
  constructor
  · rintro ⟨nr,m,k,s,v,im,sk,fs,sz,sv,step,off⟩
    refine ⟨nr,m,k,s,v,im,sk,fs,sz,sv,?_,off⟩
    intro i hi
    obtain ⟨j,a,c,t,sj,ia,jc,rt,add⟩ := step i hi
    exact ⟨j,a,c,t,sj,ia,jc,(stepRead h hl coord lift n i t).mp rt,add⟩
  · rintro ⟨nr,m,k,s,v,im,sk,fs,sz,sv,step,off⟩
    refine ⟨nr,m,k,s,v,im,sk,fs,sz,sv,?_,off⟩
    intro i hi
    obtain ⟨j,a,c,t,sj,ia,jc,rt,add⟩ := step i hi
    exact ⟨j,a,c,t,sj,ia,jc,(stepRead h hl coord lift n i t).mpr rt,add⟩

theorem changeTape (h : d.Inputs K) (hl : d.fair L) (p r : M) (eo : d.evenOdd p r)
    (g : M) (sel : g = p ∨ g = r) (A B a : M) (_ea : d.event A) (_eb : d.event B)
    (lift : Data.lifted g A B) (row : d.row L K A a) : d.row L K B a := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨F,coord⟩ := coordinateIndex h.zf eo g sel
  obtain ⟨f,ff,ef,na,ub,least⟩ := row
  obtain ⟨t,ft,et⟩ := (zf842 h.zf).assign d.C (fun x v => ∃ y, IU842.G g x y ∧ IU842.G f y v)
    (by fm) d.num (by
      intro x xc
      obtain ⟨y,⟨yc,xy⟩,_⟩ := coord.fn'.2 x xc
      obtain ⟨v,⟨_,yv⟩,_⟩ := ff.2 _ yc
      refine ⟨v,⟨y,xy,yv⟩,?_⟩
      rintro w ⟨u,xu,uw⟩
      obtain rfl := apUnique coord.fn' xu xy
      exact apUnique ff uw yv)
    (fun _ _ _ q => (apTyped ff.1 q.choose_spec.2).2)
  have rel' : Data.lifted g f t := by
    intro x y xy v
    constructor
    · intro xv
      obtain ⟨_,s,xs,sv⟩ := (et _ _).mp xv
      exact apUnique coord.fn' xs xy ▸ sv
    · exact fun yv => (et _ _).mpr ⟨(apTyped coord.fn'.1 xy).1,y,xy,yv⟩
  refine ⟨t,fn842.mp ft,?_,na,?_,?_⟩
  · intro x v xc
    obtain ⟨y,⟨yc,xy⟩,_⟩ := coord.fn'.2 _ xc
    rw [rel' _ _ xy,ef y v yc]
    have e : ap B x = ap A y := funext fun w => propext (lift _ _ xy w)
    change read K (ap A y) v ↔ read K (ap B x) v
    rw [e]
  · rintro v ⟨n,nn,rn⟩
    exact ub _ ⟨n,nn,(sameLower h hl coord rel' n v).mpr rn⟩
  · intro w nw bd
    exact least w nw (fun v ⟨n,nn,rn⟩ => bd v ⟨n,nn,(sameLower h hl coord rel' n v).mp rn⟩)
end
end IU841.Link
